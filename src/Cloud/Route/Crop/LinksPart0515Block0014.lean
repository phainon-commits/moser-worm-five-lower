import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0515Block0014
import Cloud.Route.Crop.Target0515
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0515Block0014
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((515,2012,2,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-419090569804290),(-2719696793371279,0),(0,2152720621883097)]),((515,2012,6,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-419090569804290),(-2719696793371279,0),(0,2152720621883097)]),((515,2039,2,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-114838187618245),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,2039,3,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-354087414222675),(-2719696793371279,0),(0,2152720621883097)]),((515,2039,4,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-271729907692966),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,2039,5,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-114838187618245),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,2039,6,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-354087414222675),(-2719696793371279,0),(0,2152720621883097)]),((515,2039,7,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-271729907692966),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,2039,8,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-289083538065120),(-2719696793371279,0),(0,2152720621883097)]),((515,2039,9,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-271729907692966),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,2039,10,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-289083538065120),(-2719696793371279,0),(0,2152720621883097)]),((515,2087,0,0),[(58951981266903670,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(-8499052479285246,-8159090380113836),(-2152720621883098,-1076360310941549),(-12238635570170754,-10878787173485114),(-2152720621883098,-657459252609577),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,2087,1,0),[(58951981266903670,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(-8839014578456656,-8499052479285246),(-2152720621883098,-1076360310941549),(-12238635570170754,-10878787173485114),(-2152720621883098,-657459252609577),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,2087,2,0),[(58951981266903670,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(-8499052479285246,-8159090380113836),(-2152720621883098,-1076360310941549),(-12238635570170754,-10878787173485114),(-2152720621883098,-657450605698292),(-5439393586742557,-4079545190056918),(0,1076360310941548)]),((515,2087,3,0),[(58951981266903670,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(-8839014578456656,-8499052479285246),(-2152720621883098,-1076360310941549),(-12238635570170754,-10878787173485114),(-2152720621883098,-657450605698292),(-5439393586742557,-4079545190056918),(0,1076360310941548)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0515.rows batchQueries = true := by native_decide
theorem linksP515L2012S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2012S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2012S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP515L2012S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2012S4O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2012S4O0.localLedger at h
  simp at h
theorem linksP515L2012S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2012S6O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2012S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP515L2039S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2039S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2039S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP515L2039S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2039S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2039S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP515L2039S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2039S4O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2039S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP515L2039S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2039S5O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2039S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP515L2039S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2039S6O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2039S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP515L2039S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2039S7O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2039S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP515L2039S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2039S8O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2039S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP515L2039S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2039S9O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2039S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP515L2039S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2039S10O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2039S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP515L2087S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2087S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2087S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP515L2087S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2087S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2087S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP515L2087S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2087S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2087S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP515L2087S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L2087S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L2087S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0515Block0014
