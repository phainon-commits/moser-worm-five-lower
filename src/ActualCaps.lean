import ActualHulls
import LastCaps
open Set Complex MeasureTheory MoserWorm MoserWorm.GlobalStrict.Four
open scoped ENNReal
namespace FifthStrict.LastCaps

theorem normHull5_budget (p : Placement) (w : ℂ ≃ᵢ ℂ) (h : normArea5 p w ≤ budget) :
    volume (normHull5 p w) ≤ ENNReal.ofReal budget := by
  rw [← normArea_volume]
  exact ENNReal.ofReal_le_ofReal h

theorem actualCap0 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes 0) p)
    (cheap : normArea5 p w ≤ budget) (x : ℂ) (hx : x ∈ normHull5 p w) :
    (0 : ℝ)*(10000000*x.re)+(-9999800 : ℝ)*(10000000*x.im) ≤ (11876888428559095760058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) :=
  cap_0 (labeledVertex p) (LastRect.actual_inside 0 p source) (native4_subset5 p w)
    (normHull5_convex p w) (normHull5_budget p w cheap) x hx
theorem actualCap1 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes 0) p)
    (cheap : normArea5 p w ≤ budget) (x : ℂ) (hx : x ∈ normHull5 p w) :
    (379642 : ℝ)*(10000000*x.re)+(8526986 : ℝ)*(10000000*x.im) ≤ (2584636194460970760058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) :=
  cap_1 (labeledVertex p) (LastRect.actual_inside 0 p source) (native4_subset5 p w)
    (normHull5_convex p w) (normHull5_budget p w cheap) x hx
theorem actualCap2 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes 0) p)
    (cheap : normArea5 p w ≤ budget)
    (hl : (8622705226953991/36028797018963968 : ℝ) ≤ placementArea p) (x : ℂ) (hx : x ∈ normHull5 p w) :
    (-3771950 : ℝ)*(10000000*x.re)+(-6736509 : ℝ)*(10000000*x.im) ≤ (11956334500135534383190509290111799469001853093445594677769344623188515799479035281710730150589/625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) :=
  cap_2 (labeledVertex p) (LastRect.actual_inside 0 p source) (native4_subset5 p w)
    (normHull5_convex p w) (normHull5_budget p w cheap) (by rwa [hull_of_labels]) x hx
theorem actualCap3 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes 0) p)
    (cheap : normArea5 p w ≤ budget)
    (hl : (8622705226953991/36028797018963968 : ℝ) ≤ placementArea p) (x : ℂ) (hx : x ∈ normHull5 p w) :
    (3771950 : ℝ)*(10000000*x.re)+(-3263291 : ℝ)*(10000000*x.im) ≤ (11905363973509113752568253478286061276946129463553722271763485248188515799479035281710730150589/625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) :=
  cap_3 (labeledVertex p) (LastRect.actual_inside 0 p source) (native4_subset5 p w)
    (normHull5_convex p w) (normHull5_budget p w cheap) (by rwa [hull_of_labels]) x hx
theorem actualCap4 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes 0) p)
    (cheap : normArea5 p w ≤ budget)
    (hl : (8622705226953991/36028797018963968 : ℝ) ≤ placementArea p) (x : ℂ) (hx : x ∈ normHull5 p w) :
    (931939 : ℝ)*(10000000*x.re)+(4902413 : ℝ)*(10000000*x.im) ≤ (3033294170068601374765673392035944157384365051925475964390438373188515799479035281710730150589/625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) :=
  cap_4 (labeledVertex p) (LastRect.actual_inside 0 p source) (native4_subset5 p w)
    (normHull5_convex p w) (normHull5_budget p w cheap) (by rwa [hull_of_labels]) x hx
theorem actualCap5 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes 0) p)
    (cheap : normArea5 p w ≤ budget)
    (hl : (8622705226953991/36028797018963968 : ℝ) ≤ placementArea p) (x : ℂ) (hx : x ∈ normHull5 p w) :
    (-552297 : ℝ)*(10000000*x.re)+(3624573 : ℝ)*(10000000*x.im) ≤ (2191321231382560530092157896780343985653162188768680462681453998188515799479035281710730150589/625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) :=
  cap_5 (labeledVertex p) (LastRect.actual_inside 0 p source) (native4_subset5 p w)
    (normHull5_convex p w) (normHull5_budget p w cheap) (by rwa [hull_of_labels]) x hx
theorem actualCap6 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes 1) p)
    (cheap : normArea5 p w ≤ budget) (x : ℂ) (hx : x ∈ normHull5 p w) :
    (0 : ℝ)*(10000000*x.re)+(-9999800 : ℝ)*(10000000*x.im) ≤ (11878299021614095760058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) :=
  cap_6 (labeledVertex p) (LastRect.actual_inside 1 p source) (native4_subset5 p w)
    (normHull5_convex p w) (normHull5_budget p w cheap) x hx
theorem actualCap7 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes 1) p)
    (cheap : normArea5 p w ≤ budget) (x : ℂ) (hx : x ∈ normHull5 p w) :
    (379643 : ℝ)*(10000000*x.re)+(8526985 : ℝ)*(10000000*x.im) ≤ (2584541801053470760058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) :=
  cap_7 (labeledVertex p) (LastRect.actual_inside 1 p source) (native4_subset5 p w)
    (normHull5_convex p w) (normHull5_budget p w cheap) x hx
theorem actualCap8 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes 1) p)
    (cheap : normArea5 p w ≤ budget)
    (hl : (8624758145247907/36028797018963968 : ℝ) ≤ placementArea p) (x : ℂ) (hx : x ∈ normHull5 p w) :
    (-3771950 : ℝ)*(10000000*x.re)+(-6724733 : ℝ)*(10000000*x.im) ≤ (11943503920689524900163641816402312524757435265869195828282039935688515799479035281710730150589/625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) :=
  cap_8 (labeledVertex p) (LastRect.actual_inside 1 p source) (native4_subset5 p w)
    (normHull5_convex p w) (normHull5_budget p w cheap) (by rwa [hull_of_labels]) x hx
theorem actualCap9 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes 1) p)
    (cheap : normArea5 p w ≤ budget)
    (hl : (8624758145247907/36028797018963968 : ℝ) ≤ placementArea p) (x : ℂ) (hx : x ∈ normHull5 p w) :
    (3771950 : ℝ)*(10000000*x.re)+(-3275067 : ℝ)*(10000000*x.im) ≤ (11891548553062437483969736734695140835525962710321243176304500873188515799479035281710730150589/625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) :=
  cap_9 (labeledVertex p) (LastRect.actual_inside 1 p source) (native4_subset5 p w)
    (normHull5_convex p w) (normHull5_budget p w cheap) (by rwa [hull_of_labels]) x hx
theorem actualCap10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes 1) p)
    (cheap : normArea5 p w ≤ budget)
    (hl : (8624758145247907/36028797018963968 : ℝ) ≤ placementArea p) (x : ℂ) (hx : x ∈ normHull5 p w) :
    (931938 : ℝ)*(10000000*x.re)+(4914186 : ℝ)*(10000000*x.im) ≤ (3019367581295151932645727439635160617569199483782346615635555560688515799479035281710730150589/625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) :=
  cap_10 (labeledVertex p) (LastRect.actual_inside 1 p source) (native4_subset5 p w)
    (normHull5_convex p w) (normHull5_budget p w cheap) (by rwa [hull_of_labels]) x hx
theorem actualCap11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes 1) p)
    (cheap : normArea5 p w ≤ budget)
    (hl : (8624758145247907/36028797018963968 : ℝ) ≤ placementArea p) (x : ℂ) (hx : x ∈ normHull5 p w) :
    (-552295 : ℝ)*(10000000*x.re)+(3612799 : ℝ)*(10000000*x.im) ≤ (2179185184536641511775578078529599547606921940982635388218563373188515799479035281710730150589/625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) :=
  cap_11 (labeledVertex p) (LastRect.actual_inside 1 p source) (native4_subset5 p w)
    (normHull5_convex p w) (normHull5_budget p w cheap) (by rwa [hull_of_labels]) x hx
theorem actualCap12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes 2) p)
    (cheap : normArea5 p w ≤ budget) (x : ℂ) (hx : x ∈ normHull5 p w) :
    (0 : ℝ)*(10000000*x.re)+(-9999800 : ℝ)*(10000000*x.im) ≤ (11871883317051283260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) :=
  cap_12 (labeledVertex p) (LastRect.actual_inside 2 p source) (native4_subset5 p w)
    (normHull5_convex p w) (normHull5_budget p w cheap) x hx
theorem actualCap13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes 2) p)
    (cheap : normArea5 p w ≤ budget)
    (hl : (17250952816530673/72057594037927936 : ℝ) ≤ placementArea p) (x : ℂ) (hx : x ∈ normHull5 p w) :
    (-3766360 : ℝ)*(10000000*x.re)+(-6732502 : ℝ)*(10000000*x.im) ≤ (11933465814869598224997574294086640957345225568801458248936336810688515799479035281710730150589/625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) :=
  cap_13 (labeledVertex p) (LastRect.actual_inside 2 p source) (native4_subset5 p w)
    (normHull5_convex p w) (normHull5_budget p w cheap) (by rwa [hull_of_labels]) x hx
theorem actualCap14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes 2) p)
    (cheap : normArea5 p w ≤ budget)
    (hl : (17250952816530673/72057594037927936 : ℝ) ≤ placementArea p) (x : ℂ) (hx : x ∈ normHull5 p w) :
    (3766360 : ℝ)*(10000000*x.re)+(-3267298 : ℝ)*(10000000*x.im) ≤ (11877510972801951101583609877892408103604539018065030941807430560688515799479035281710730150589/625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) :=
  cap_14 (labeledVertex p) (LastRect.actual_inside 2 p source) (native4_subset5 p w)
    (normHull5_convex p w) (normHull5_budget p w cheap) (by rwa [hull_of_labels]) x hx
theorem actualCap15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes 2) p)
    (cheap : normArea5 p w ≤ budget)
    (hl : (17250952816530673/72057594037927936 : ℝ) ≤ placementArea p) (x : ℂ) (hx : x ∈ normHull5 p w) :
    (933264 : ℝ)*(10000000*x.re)+(4921178 : ℝ)*(10000000*x.im) ≤ (3042784223530691527708532977563501599603769089967306027256649310688515799479035281710730150589/625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) :=
  cap_15 (labeledVertex p) (LastRect.actual_inside 2 p source) (native4_subset5 p w)
    (normHull5_convex p w) (normHull5_budget p w cheap) (by rwa [hull_of_labels]) x hx
theorem actualCap16 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes 2) p)
    (cheap : normArea5 p w ≤ budget)
    (hl : (17250952816530673/72057594037927936 : ℝ) ≤ placementArea p) (x : ℂ) (hx : x ∈ normHull5 p w) :
    (-553621 : ℝ)*(10000000*x.re)+(3605808 : ℝ)*(10000000*x.im) ≤ (2169669145793198539142620187174978109566582087368066677891414935688515799479035281710730150589/625000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) :=
  cap_16 (labeledVertex p) (LastRect.actual_inside 2 p source) (native4_subset5 p w)
    (normHull5_convex p w) (normHull5_budget p w cheap) (by rwa [hull_of_labels]) x hx
#print axioms actualCap0
#print axioms actualCap16
end FifthStrict.LastCaps
