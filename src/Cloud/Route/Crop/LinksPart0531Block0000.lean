import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0531Block0000
import Cloud.Route.Crop.Target0531
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0531Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((531,196,0,0),[(64847179393594037,66026219018932111),(332489174345336692,339563412097365133),(0,1768559438007110),(-13598483966856393,-10878787173485114),(-8331727765349754,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(1359848396685639,1699810495857048),(0,2152720621883097)]),((531,214,0,0),[(64847179393594037,66026219018932111),(325414936593308252,332489174345336692),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-4305441243766195,-449351156420518),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,679924198342819),(0,2152720621883097)]),((531,228,0,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8072702332061615,-7534522176590841),(-10878787173485114,-5439393586742557),(-8610882487532389,-6344617111844026),(0,2719696793371278),(0,2774819051370443)]),((531,238,0,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4596844315783395),(0,2719696793371278),(0,3608317888518440)]),((531,241,0,0),[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-3767261088295421),(-15374199617021020,-10878787173485114),(-7912704929683859,-4305441243766195),(0,2719696793371278),(0,2875024503367406)]),((531,241,1,0),[(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,-250882925161853),(0,2719696793371278),(0,4305441243766194)]),((531,245,0,0),[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-2690900777353873,-2152720621883098),(-10878787173485114,-5956078961911816),(-4305441243766195,-2420342526139961),(0,2719696793371278),(0,2861114505414325)]),((531,334,0,0),[(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(0,1768559438007110),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-1626835653683014),(0,1359848396685639),(2152720621883097,2690900777353871)]),((531,352,2,0),[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2724737582362201),(0,1359848396685639),(0,1076360310941548)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0531.rows batchQueries = true := by native_decide
theorem linksP531L196S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P531L196S0O0.localLedger k = some b → Target0531.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P531L196S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP531L214S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P531L214S0O0.localLedger k = some b → Target0531.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P531L214S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP531L228S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P531L228S0O0.localLedger k = some b → Target0531.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P531L228S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP531L238S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P531L238S0O0.localLedger k = some b → Target0531.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P531L238S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP531L241S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P531L241S0O0.localLedger k = some b → Target0531.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P531L241S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP531L241S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P531L241S1O0.localLedger k = some b → Target0531.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P531L241S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP531L245S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P531L245S0O0.localLedger k = some b → Target0531.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P531L245S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP531L334S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P531L334S0O0.localLedger k = some b → Target0531.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P531L334S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP531L352S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P531L352S2O0.localLedger k = some b → Target0531.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P531L352S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0531Block0000
