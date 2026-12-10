import Mathlib

/-!
# Embeddings of finite dimensional metric spaces
This files proves that any finite dimensional compact metric spaces admits
an embedding into R^{2n+1}
-/


variable {X Y : Type*}

def epsilonInjective [MetricSpace X] [MetricSpace Y] (f : X → Y) (ε : ℝ) : Prop :=
∀ y , Bornology.IsBounded (f ⁻¹' {y}) ∧ Metric.diam (f ⁻¹' {y}) < ε

/-
TODO:
- Show the space of epsilon embeddings is dense under the right assumptions
- Define general position
-/

lemma exists_pow_inv_lt_of_pos {ε : ℝ} (hε : ε > 0) : ∃ N, (1 / 2) ^ N < ε := exists_pow_lt_of_lt_one hε (by norm_num)


lemma stabilityOfEpsilonInjective [MetricSpace X] [CompactSpace X] [MetricSpace Y] (f : X → Y)
    (hf1 : Continuous f) (ε : ℝ) (hf2 : epsilonInjective f ε) :
    ∃ δ > 0 , ∀ x y , dist (f x) (f y) < δ → dist x y < ε := by
  by_contra! hcontra

  -- we can find a pair of sequences ...
  obtain ⟨x, y, hdf, hd⟩ : ∃ x y : ℕ → X,
      Filter.Tendsto (fun n ↦ dist (f (x n)) (f (y n))) .atTop (nhds 0) ∧
      ∀ n, ε ≤ (dist (x n) (y n)) := by
    choose x y hdf hd using (fun n ↦ hcontra ((1 / 2) ^ n) (by norm_num))
    refine ⟨x, y, ?_, hd⟩
    simp only [Metric.tendsto_atTop, dist_zero_right, norm, abs_dist]
    intro ε' hε'
    obtain ⟨N, hN⟩ := exists_pow_inv_lt_of_pos hε'
    refine ⟨N, fun n hn ↦ ?_⟩
    have : ((1 : ℝ) / 2) ^ n ≤ ((1 : ℝ) / 2) ^ N :=
      pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num) |>.mpr hn
    order [hdf n]

  -- we can find a pair of convergent subsequences ...
  obtain ⟨x₀, i, himono, hxi⟩ := CompactSpace.tendsto_subseq x
  obtain ⟨y₀, j, hjmono, hyij⟩ := CompactSpace.tendsto_subseq (y ∘ i)
  have hijmono : StrictMono (i ∘ j) := himono.comp hjmono
  have hxij := Filter.Tendsto.comp hxi hjmono.tendsto_atTop

  -- we see that ..., so ...
  have hfd₀ : dist (f x₀) (f y₀) = 0 := by
    rw [continuous_iff_seqContinuous] at hf1
    have h1 := Filter.Tendsto.dist (hf1 hxij) (hf1 hyij)
    have h2 := Filter.Tendsto.comp hdf hijmono.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  rw [dist_eq_zero] at hfd₀

  -- (so ...)
  have hd₀ : dist x₀ y₀ < ε := by
    obtain ⟨hb, h⟩ := hf2 (f x₀)
    have hx₀ : x₀ ∈ f ⁻¹' {f x₀} := by simp
    have hy₀ : y₀ ∈ f ⁻¹' {f x₀} := by simp [hfd₀]
    order [Metric.dist_le_diam_of_mem hb hx₀ hy₀]

  -- on the other hand, ...
  have : ε ≤ dist x₀ y₀ := by
    have h1 := Filter.Tendsto.dist hxij hyij
    exact ge_of_tendsto' h1 fun n ↦ hd ((i ∘ j) n)
  order

variable (X Y) in
def spaceOfEpsilonInjective [MetricSpace X] [CompactSpace X] [MetricSpace Y] (ε : ℝ) :=
  {f : C(X, Y) | epsilonInjective f ε}

variable (X Y) in
def spaceOfEmbeddings [MetricSpace X] [CompactSpace X] [MetricSpace Y] :=
  {f : C(X, Y) | Topology.IsEmbedding f}

lemma epsilonInjectiveMonotone [MetricSpace X] [MetricSpace Y] {f : X → Y} {ε : ℝ} {δ : ℝ }
    (hδ : ε < δ) (hf : epsilonInjective f ε) : epsilonInjective f δ :=
  fun y ↦ ⟨(hf y).left, lt_trans (hf y).right hδ⟩

lemma diameterIsAttained [MetricSpace X] (S : Set X) (hS : IsCompact S) (ne_S : S.Nonempty) :
    ∃ w ∈ S, ∃ z ∈  S, dist w z = Metric.diam S := by
  obtain ⟨⟨w, z⟩, ⟨hw, hz⟩, hwz⟩ :=
    hS.prod hS |>.exists_isMaxOn (ne_S.prod ne_S) continuous_dist.continuousOn
  simp only [isMaxOn_iff, Set.mem_prod, and_imp, Prod.forall] at hw hz hwz
  refine ⟨w, hw, z, hz, le_antisymm ?_ ?_⟩
  · exact Metric.dist_le_diam_of_mem hS.isBounded hw hz
  · exact Metric.diam_le_of_forall_dist_le_of_nonempty ne_S fun x hx y hy ↦ hwz x y hx hy

lemma epsilonInjectiveOpen [MetricSpace X] [CompactSpace X] [MetricSpace Y] (ε : ℝ) (hε : 0 < ε) :
    IsOpen (spaceOfEpsilonInjective X Y ε) := by
  rw [Metric.isOpen_iff]
  intro f hf
  simp only [spaceOfEpsilonInjective, Set.mem_ofPred_eq] at hf
  obtain ⟨δ, hhδ, hδ⟩ := stabilityOfEpsilonInjective f f.continuous_toFun ε hf
  refine ⟨δ/2, by linarith, fun g hg ↦ ?_⟩
  simp only [spaceOfEpsilonInjective, epsilonInjective, Set.mem_ofPred_eq]

  refine fun y ↦ ⟨Metric.isBounded_of_compactSpace, ?_⟩

  rw [Metric.mem_ball, ContinuousMap.dist_lt_iff (by linarith)] at hg

  have hcalc {a b : X} (hab : g a = g b) : dist a b < ε := hδ a b (calc
    _ ≤ dist (f a) (g a) + dist (g a) (f b) := dist_triangle (f a) (g a) (f b)
    _ ≤ dist (f a) (g a) + (dist (g a) (g b) + dist (g b) (f b)) := by
      simp [dist_triangle (g a) (g b) (f b)]
    _ = dist (f a) (g a) + dist (g b) (f b) := by simp [hab]
    _ < δ := by linarith [dist_comm (g a) _ ▸ hg a, hg b])

  have cpt_fibs : IsCompact (g ⁻¹' {y}) :=
    IsCompact.preimage_continuous (by simp) g.continuous_toFun

  by_cases! h : g ⁻¹' {y} = ∅
  · simp [h, hε]
  · obtain ⟨w, hw, z, hz, hwz⟩ := diameterIsAttained (g ⁻¹' {y}) cpt_fibs h
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hw hz
    exact hwz ▸ hcalc (hz ▸ hw)

lemma epsilonInjective_to_injective [MetricSpace X] [MetricSpace Y] {f : X → Y}
    (hf : ∀ ε > 0, epsilonInjective f ε) : f.Injective := by
  intro a b hhf
  rw [← zero_eq_dist]
  refine le_antisymm dist_nonneg (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  have ⟨hbound, bound⟩ := hf ε hε (f a)
  have ha : a ∈ f ⁻¹' {f a} := by simp
  have hb : b ∈ f ⁻¹' {f a} := by simp [hhf]
  linarith [Metric.dist_le_diam_of_mem hbound ha hb]

lemma injective_to_epsilonInjective [MetricSpace X] [MetricSpace Y] {f : X → Y} (h : f.Injective) {ε : ℝ} (hε : ε > 0) : epsilonInjective f ε := by
  intro y
  by_cases! h : f ⁻¹' {y} = ∅
  · simp [h, hε]
  · have ⟨x, hx ⟩  : ∃ (x : X) , f ⁻¹' {y} = {x} := by
      obtain ⟨x, hx⟩ := h
      use x
      ext a
      constructor
      ·intro hf
       simp only [Set.mem_singleton_iff] at hx hf ⊢
       rw [← hx] at hf
       exact h hf
      ·intro ha
       simp only [Set.mem_singleton_iff] at ha
       rw [ha]
       exact hx
    simp [hx, hε]

lemma intersectionOfEpsilonInjective_to_Embedding [MetricSpace X] [CompactSpace X] [MetricSpace Y] : ⋂ (n : ℕ ), spaceOfEpsilonInjective X Y ((1/2)^n) = spaceOfEmbeddings X Y := by
  ext f
  constructor
  · intro hf
    simp only [Set.mem_iInter] at hf
    apply (Continuous.isClosedEmbedding f.2 (epsilonInjective_to_injective fun ε hε ↦ ?_)).1
    obtain ⟨N, hN⟩ := exists_pow_inv_lt_of_pos hε
    specialize hf N
    simp only [spaceOfEpsilonInjective] at hf
    exact epsilonInjectiveMonotone hN hf
  · intro hf
    simp
    intro ε hε
    apply injective_to_epsilonInjective hf.2 (by simp)



theorem embeddingsDense_of_epsilonEmbeddingsDense [MetricSpace X]  [CompactSpace X] [MetricSpace Y] [CompleteSpace Y] (h : ∀ ε > 0 , Dense (spaceOfEpsilonInjective X Y ε)) : Dense (spaceOfEmbeddings X Y) := by
  rw [← intersectionOfEpsilonInjective_to_Embedding]
  apply BaireSpace.baire_property
  · simp [epsilonInjectiveOpen]
  · simp [h]


open Affine
open Metric

abbrev R (N : ℕ) := EuclideanSpace ℝ (Fin N)

def InGeneralPosition {N : ℕ} {m : ℕ} (f : Fin m → R N) :=
  ∀ s : Set (Fin m), s.ncard ≤ N + 1 → AffineIndepOn ℝ f s

lemma injectiveOfInGeneralPosition
  {N : ℕ} {m : ℕ} {f : Fin m → R N} (hN : N ≥ 1) (hf : InGeneralPosition f) :
  f.Injective := by
    intro a b hab
    unfold InGeneralPosition at hf
    let sab : Set (Fin m) := {a, b}
    have : sab.ncard ≤ N + 1 := by
      calc
        sab.ncard = sab.toFinset.card := by exact Set.ncard_eq_toFinset_card' sab
        _ ≤ 2 := by simp only [Set.toFinset_card, Fintype.card_ofFinset, Set.toFinset_singleton]; exact Finset.card_le_two (a := a) (b := b)
        _ ≤ N + 1 := by simp only [Nat.reduceLeDiff, hN]
    specialize hf sab this
    have : Set.InjOn f sab := by exact AffineIndepOn.injOn hf
    apply this (by simp [sab]) (by simp [sab]) hab

lemma perturbationOfPointsGeneralPosition
  {N : ℕ} {m : ℕ} (f : Fin m → R N) (hN : N ≥ 1) :
  ∀ δ > 0, ∃ (g : Fin m → R N), InGeneralPosition g ∧ (∀ i : Fin m, dist (f i) (g i) < δ) := by
  intro δ hδ
  induction m with
  | zero =>
    use f
    unfold InGeneralPosition
    simp only [dist_self, IsEmpty.forall_iff, and_true]
    intro s hs
    simp [Set.eq_empty_of_isEmpty s]
  | succ m  hm =>
    specialize hm (fun (x : Fin m) ↦ f ⟨x, by lia⟩)
    obtain ⟨g, ⟨hg1, hg2⟩⟩ := hm
    let hyp : Set (Fin m) → AffineSubspace ℝ (R N) := fun s ↦ affineSpan ℝ (g '' s)
    have hyp_closed : ∀ s : Set (Fin m), IsClosed (hyp s : Set (R N)) :=
      fun s ↦ AffineSubspace.closed_of_finiteDimensional (hyp s)
    have hyp_no_interior : ∀ s : Set (Fin m), s.ncard ≤ N → interior (hyp s : Set (R N)) = ∅ := by
      intro s hs
      by_contra! h'
      rw [Convex.interior_nonempty_iff_affineSpan_eq_top (by simpa [hyp] using (affineSpan ℝ (g '' s)).convex)] at h'
      refine affineSpan_image_ne_top_of_encard_le_finrank ℝ s.toFinite ?_ g ?_
      · calc
          s.encard = s.ncard := s.coe_ncard_eq_encard.symm
          _ ≤ N := ENat.natCast_le_natCast.mpr hs
          _ = Module.finrank ℝ (R N) := ENat.natCast_inj.mpr (Eq.symm (by apply finrank_euclideanSpace_fin))
      · unfold hyp at h'
        rw [← h']
        rw [(affineSpan ℝ (g '' s)).affineSpan_coe]
    have hyp_nowhere_dense : ∀ s : Set (Fin m), s.ncard ≤ N → IsNowhereDense (hyp s : Set (R N)) := by
      intro s hs
      calc
        interior (closure (hyp s)) = interior (hyp s : Set (R N)) := by rw [(hyp_closed s).closure_eq]
        _ = ∅ := by exact hyp_no_interior s hs
    let hyp_union : Set (R N) := ⋃ s : { s : Set (Fin m) // s.ncard ≤ N }, hyp s.1
    have h : interior hyp_union = ∅ := by
      apply interior_iUnion_of_isClosed
      · intro i
        apply hyp_closed i
      · intro i
        apply hyp_nowhere_dense i i.2
    have h' : Dense hyp_unionᶜ := interior_eq_empty_iff_dense_compl.mp h
    have : (ball (f ⟨m, by lia⟩) δ ∩ hyp_unionᶜ).Nonempty := Dense.inter_open_nonempty h' _ isOpen_ball (nonempty_ball.mpr hδ)
    obtain ⟨x, ⟨hx1, hx2⟩⟩ := this
    let k : Fin (m + 1) → R N := fun i ↦ if h : i < m then g ⟨i, by lia⟩ else x
    use k
    have hkInj : k.Injective := by
      intro a b hab
      unfold k at hab
      by_cases! h : (a < m) ∧ (b < m)
      · simp only [h, ↓reduceDIte] at hab
        have : g.Injective := injectiveOfInGeneralPosition hN hg1
        specialize this hab
        grind
      · by_cases! h' : a < m
        · have : ¬b < m := by exact Nat.not_lt.mpr (h h')
          simp only [h', ↓reduceDIte, this] at hab
          by_contra!
          have hx : x ∈ hyp_union := by
            use hyp ({⟨a, by lia⟩} : Set (Fin m))
            unfold hyp
            constructor
            · simp only [Set.image_singleton, Set.mem_range, Subtype.exists, exists_prop]
              use ({⟨a, by lia⟩} : Set (Fin m))
              constructor
              · simp only [Set.ncard_singleton, hN]
              simp only [Set.image_singleton, AffineSubspace.affineSpan_singleton,
                AffineSubspace.coe_singleton]
            simp [hab]
          exact (iff_false_intro hx2).mp hx
        · have : a = m := by lia
          by_cases! h'' : b < m
          · have : ¬a < m := by exact Nat.not_lt.mpr h'
            simp only [this, ↓reduceDIte, h''] at hab
            by_contra!
            have hx : x ∈ hyp_union := by
              use hyp ({⟨b, by lia⟩} : Set (Fin m))
              unfold hyp
              constructor
              · simp only [Set.image_singleton, Set.mem_range, Subtype.exists, exists_prop]
                use ({⟨b, by lia⟩} : Set (Fin m))
                constructor
                · simp only [Set.ncard_singleton, hN]
                simp only [Set.image_singleton, AffineSubspace.affineSpan_singleton,
                  AffineSubspace.coe_singleton]
              simp [hab]
            exact (iff_false_intro hx2).mp hx
          · have h' : b = m := by lia
            grind
    constructor
    · unfold InGeneralPosition
      intro s hs
      let s' := { x : Fin m | ⟨x, by lia⟩ ∈ s }
      let i : Fin m → Fin (m + 1) := fun x ↦ ⟨x, by lia⟩
      have h₁: Function.Injective i := by exact StrictMono.injective fun ⦃a b⦄ a_1 ↦ a_1
      have : s'.ncard ≤ N + 1 := by
        calc
          s'.ncard ≤ s.ncard := by exact Set.ncard_le_ncard_of_injOn i (by grind) (by exact
            h₁.injOn)
          _ ≤ N + 1 := hs
      by_cases! h' : ∀ x ∈ s, x < (⟨m, by lia⟩ : Fin (m + 1))
      · unfold InGeneralPosition at hg1
        specialize hg1 s' this
        rw [affineIndepOn_iff_image (Function.Injective.injOn hkInj)]
        have : k '' s = g '' s' := by
          ext a
          constructor
          · intro ha
            obtain ⟨b, ⟨hb1, hb2⟩⟩ := ha
            use ⟨b, h' b hb1⟩
            constructor
            · exact Set.mem_ofPred.mpr hb1
            · unfold k at hb2
              have : b < m := by exact Nat.lt_of_succ_le (h' b hb1)
              simp only [this, ↓reduceDIte] at hb2
              exact hb2
          · intro ha
            obtain ⟨b, ⟨hb1, hb2⟩⟩ := ha
            use ⟨b, by lia⟩
            constructor
            · exact Set.mem_of_subset_of_mem (fun ⦃a⦄ a_1 ↦ a_1) hb1
            · unfold k
              simp [hb2]
        rw [this]
        apply AffineIndepOn.id_image
        exact hg1
      · unfold AffineIndepOn
        have hmins : ⟨m, by lia⟩ ∈ s := by
          obtain ⟨x, ⟨hx1, hx2⟩⟩ := h'
          have : x = ⟨m, by lia⟩ := by lia
          rw [← this]
          exact hx1
        have hmlemplusone (a : Fin m) : a < m + 1 := by lia
        have hcard : {a : Fin m | ⟨a, hmlemplusone a⟩ ∈ s}.ncard ≤ N := by
          have herase : (fun x ↦ ⟨x, by lia⟩) '' {a : Fin m | ⟨a, by lia⟩ ∈ s} = s \ { ⟨m, by lia⟩ } := by
            ext z
            constructor
            · intro hz
              simp only [Set.mem_sdiff, Set.mem_singleton_iff]
              simp only [Set.mem_image, Set.mem_ofPred_eq] at hz
              obtain ⟨a, ⟨ha1, ha2⟩⟩ := hz
              rw [← ha2]
              exact ⟨ha1, by lia⟩
            · intro hz
              simp only [Set.mem_image, Set.mem_ofPred_eq]
              simp only [Set.mem_sdiff, Set.mem_singleton_iff] at hz
              use ⟨z, by lia⟩
              exact ⟨hz.1, by simp⟩
          have hcardeq : ((fun x ↦ (⟨x.val, by lia⟩ : Fin (m + 1))) '' {a : Fin m | ⟨a, by lia⟩ ∈ s}).ncard = {a : Fin m | ⟨a, by lia⟩ ∈ s}.ncard := by
            apply Set.ncard_image_of_injective
            unfold Function.Injective
            intro a₁ a₂ has
            simp only [Fin.mk.injEq] at has
            ext
            exact has
          rw [← hcardeq, herase]
          rw [Set.ncard_sdiff_singleton_of_mem hmins]
          lia
        apply AffineIndependent.affineIndependent_of_notMem_span (i := ⟨⟨m, by lia⟩, hmins⟩)
        · unfold InGeneralPosition at hg1
          have := hg1 { x | ⟨x.val, hmlemplusone x⟩ ∈ s } (by lia)
          rw [← affineIndepOn_univ_iff, affineIndepOn_iff_image (by
            refine Set.injOn_univ.mpr ?_
            apply hkInj.comp
            apply Subtype.val_injective.comp
            exact Subtype.val_injective)]
          apply AffineIndepOn.id_image at this
          have : (g '' {x | ⟨↑x, hmlemplusone x⟩ ∈ s}) = ((fun x ↦ k ↑↑x) '' (Set.univ : Set { y : s // y ≠ ⟨⟨m, by lia⟩, hmins⟩ })) := by
            ext z
            constructor
            · intro hz
              unfold k
              simp only [Set.mem_image, Set.mem_ofPred_eq, ne_eq, Set.image_univ, Set.mem_range,
                Subtype.exists, Subtype.mk.injEq] at hz ⊢
              obtain ⟨a, ⟨ha1, ha2⟩⟩ := hz
              use ⟨a.val, by lia⟩
              grind
            · intro hz
              unfold k at hz
              simp only [ne_eq, Set.image_univ, Set.mem_range, Subtype.exists, Subtype.mk.injEq,
                Set.mem_image, Set.mem_ofPred_eq] at hz ⊢
              obtain ⟨a, ⟨h1, ⟨h2, h3⟩⟩⟩ := hz
              use ⟨a.val, by lia⟩
              grind
          rwa [← this]
        · have h : (fun x ↦ k x.val) '' {x : s | x ≠ ⟨⟨m, by lia⟩, hmins⟩} = g '' ({x | ⟨x.val, by lia⟩ ∈ s } : Set (Fin m)) := by
            ext y
            simp only [ne_eq, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Subtype.mk.injEq,
              exists_and_left, k]
            constructor
            · intro hy
              obtain ⟨a, ⟨ha1, ⟨b, hb⟩⟩⟩ := hy
              use ⟨a, by lia⟩
              constructor
              · simp only [Fin.eta, b]
              rw [← hb]
              simp [show a < m by lia]
            · intro hy
              obtain ⟨a, ⟨ha1, ha2⟩⟩ := hy
              use ⟨a.val, by lia⟩
              exact ⟨by lia, ⟨ha1, by simp [ha2]⟩⟩
          simp only [k, ne_eq, lt_self_iff_false, ↓reduceDIte]
          rw [h]
          by_contra hx
          apply hx2
          unfold hyp_union
          rw [@Set.mem_iUnion]
          use ⟨{a | ⟨a, by lia⟩ ∈ s}, hcard⟩
          unfold hyp
          simp [hx]
    · intro i
      by_cases h : i < m
      · unfold k
        simp only [h, ↓reduceDIte]
        exact hg2 ⟨i, by lia⟩
      · unfold k
        simp only [h, ↓reduceDIte]
        have : i = ⟨m, by lia⟩ := by lia
        rw [this]
        rw [← Metric.mem_ball']
        exact hx1
