import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0515Block0013
import Cloud.Route.Crop.Target0515
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0515Block0013
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((515,1854,7,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-4305441243766195,-361235527551238),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1854,9,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-4305441243766195,-1136681884638519),(-2719696793371279,0),(0,2152720621883097)]),((515,1854,11,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-4305441243766195,-962432931311942),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1854,14,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-317078633924796),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1854,16,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-484094445961845),(-2719696793371279,0),(0,2152720621883097)]),((515,1856,0,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,3979258735515997),(-16318180760227671,-14958332363542032),(-4305441243766195,-3229080932824647),(-14958332363542032,-13598483966856393),(-4305441243766195,-2253859219722851),(-5439393586742557,-4079545190056918),(0,538180155470774)]),((515,1857,0,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,3979258735515997),(-13598483966856393,-12238635570170754),(-4305441243766195,-3229080932824647),(-14958332363542032,-13598483966856393),(-4305441243766195,-2410825879695372),(-5439393586742557,-4079545190056918),(0,538180155470774)]),((515,1857,1,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-4305441243766195,-3229080932824647),(-16318180760227671,-13598483966856393),(-4305441243766195,-2558510080403926),(-5439393586742557,-4079545190056918),(0,1076360310941548)]),((515,1857,2,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-4305441243766195,-3229080932824647),(-13598483966856393,-10878787173485114),(-4305441243766195,-2707502126444269),(-5439393586742557,-4079545190056918),(0,1076360310941548)]),((515,1877,5,0),[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,-98470305132530),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]),((515,1921,0,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,4421398595017775),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-12238635570170754,-10878787173485114),(-2152720621883098,-50358890745286),(-5439393586742557,-2719696793371279),(1076360310941548,1345450388676935)]),((515,1922,2,0),[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-2152720621883098,-106525623570030),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0515.rows batchQueries = true := by native_decide
theorem linksP515L1854S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1854S6O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1854S6O0.localLedger at h
  simp at h
theorem linksP515L1854S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1854S7O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1854S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP515L1854S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1854S8O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1854S8O0.localLedger at h
  simp at h
theorem linksP515L1854S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1854S9O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1854S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP515L1854S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1854S10O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1854S10O0.localLedger at h
  simp at h
theorem linksP515L1854S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1854S11O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1854S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP515L1854S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1854S12O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1854S12O0.localLedger at h
  simp at h
theorem linksP515L1854S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1854S14O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1854S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP515L1854S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1854S16O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1854S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP515L1856S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1856S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1856S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP515L1857S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1857S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1857S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP515L1857S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1857S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1857S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP515L1857S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1857S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1857S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP515L1877S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1877S5O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1877S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP515L1921S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1921S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1921S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP515L1922S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1922S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1922S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0515Block0013
