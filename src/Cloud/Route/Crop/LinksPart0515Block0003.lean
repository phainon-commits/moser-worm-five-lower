import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0515Block0003
import Cloud.Route.Crop.Target0515
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0515Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((515,1033,11,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-568078292388991),(-2719696793371279,0),(0,2152720621883097)]),((515,1033,12,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-2152720621883098,-865682640949097),(-2719696793371279,0),(0,2152720621883097)]),((515,1037,3,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-1614540466412324,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,-754569110366671),(-2719696793371279,0),(0,2152720621883097)]),((515,1038,0,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1076360310941549,-807270233206162),(-10878787173485114,-8159090380113836),(-2152720621883098,-1042562417033998),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1038,4,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,-443650680156178),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1058,1,0),[(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-4305441243766195,-2204193523032210),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((515,1142,1,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-3972399691034176,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2474381398212765),(-2719696793371279,0),(0,2152720621883097)]),((515,1142,2,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-558135064987697),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1142,3,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-1635529402403690),(-2719696793371279,0),(0,2152720621883097)]),((515,1142,4,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-433187917501870),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1142,5,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-1635529402403690),(-2719696793371279,0),(0,2152720621883097)]),((515,1146,1,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1449653956279093),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1146,2,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1570525526246135),(-2719696793371279,0),(0,2152720621883097)]),((515,1146,3,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1449653956279093),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1146,4,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1570525526246135),(-2719696793371279,0),(0,2152720621883097)]),((515,1146,5,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-1606544955777874),(-5439393586742557,-2719696793371279),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0515.rows batchQueries = true := by native_decide
theorem linksP515L1033S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1033S11O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1033S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP515L1033S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1033S12O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1033S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP515L1037S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1037S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1037S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP515L1038S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1038S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1038S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP515L1038S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1038S4O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1038S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP515L1058S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1058S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1058S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP515L1142S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1142S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1142S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP515L1142S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1142S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1142S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP515L1142S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1142S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1142S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP515L1142S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1142S4O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1142S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP515L1142S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1142S5O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1142S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP515L1146S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1146S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1146S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP515L1146S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1146S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1146S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP515L1146S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1146S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1146S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP515L1146S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1146S4O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1146S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP515L1146S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1146S5O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1146S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0515Block0003
