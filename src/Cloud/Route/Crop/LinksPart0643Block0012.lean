import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0643Block0012
import Cloud.Route.Crop.Target0643
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0643Block0012
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((643,4170,3,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2285581854922109),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]),((643,4170,4,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1738449263968062),(-2719696793371279,0),(2152720621883097,3229080932824645)]),((643,4170,7,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-844915642347366),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]),((643,4170,9,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-289722688924237),(-2719696793371279,0),(2152720621883097,3229080932824645)]),((643,4170,11,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-289722688924237),(-2719696793371279,0),(2152720621883097,3229080932824645)]),((643,4170,13,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2285581854922109),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]),((643,4170,14,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1738449263968062),(-2719696793371279,0),(2152720621883097,3229080932824645)]),((643,4170,15,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2645573668400253),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]),((643,4170,16,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2113906798854567),(-2719696793371279,0),(2152720621883097,3229080932824645)]),((643,4170,17,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2645573668400253),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]),((643,4170,18,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2113906798854567),(-2719696793371279,0),(2152720621883097,3229080932824645)]),((643,4353,0,0),[(66026219018932111,67205258644270184),(332489174345336692,336026293221350912),(222396349329394090,222838489188895868),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-9518938776799475,-8159090380113836),(-6395765033244029,-4305441243766195),(-2719696793371279,-1359848396685640),(2152720621883097,3714906202195283)]),((643,4353,1,0),[(66026219018932111,67205258644270184),(332489174345336692,336026293221350912),(222396349329394090,222838489188895868),(-10878787173485114,-9518938776799475),(-4229526406719416,-2152720621883098),(-10878787173485114,-9518938776799475),(-6390218760230930,-4305441243766195),(-2719696793371279,-1359848396685640),(2152720621883097,3714437827834037)]),((643,4353,3,0),[(66026219018932111,68384298269608258),(328952055469322472,332489174345336692),(221069929750888758,222838489188895868),(-10878787173485114,-9518938776799475),(-3580306939988076,-2152720621883098),(-10878787173485114,-8320868685928237),(-4305441243766195,-3260645761892959),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]),((643,4353,4,0),[(66026219018932111,68384298269608258),(332489174345336692,336026293221350912),(221069929750888758,222838489188895868),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2538310175067274),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]),((643,4414,0,0),[(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(215764251436867428,219301370312881648),(-27196967933712784,-21757574346970227),(-550509209810664,0),(-21757574346970227,-19008042467075514),(-3006496465993367,-1777153559453655),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0643.rows batchQueries = true := by native_decide
theorem linksP643L4170S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4170S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4170S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP643L4170S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4170S4O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4170S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP643L4170S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4170S7O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4170S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP643L4170S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4170S9O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4170S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP643L4170S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4170S11O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4170S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP643L4170S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4170S13O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4170S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP643L4170S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4170S14O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4170S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP643L4170S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4170S15O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4170S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP643L4170S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4170S16O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4170S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP643L4170S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4170S17O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4170S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP643L4170S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4170S18O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4170S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP643L4353S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4353S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4353S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP643L4353S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4353S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4353S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP643L4353S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4353S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4353S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP643L4353S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4353S4O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4353S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP643L4414S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4414S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4414S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0643Block0012
