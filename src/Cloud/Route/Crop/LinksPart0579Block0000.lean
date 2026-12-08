import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0579Block0000
import Cloud.Route.Crop.Target0579
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0579Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((579,184,0,0),[(63078619955586927,63668139768255964),(332489174345336692,336026293221350912),(0,1768559438007110),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4830831896871176),(-2719696793371279,-1359848396685640),(0,538180155470774)]),((579,184,2,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,1768559438007110),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4973227790753287),(-2719696793371279,-1359848396685640),(0,1076360310941548)]),((579,209,0,0),[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(0,3537118876014220),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-4703550803914461),(-1359848396685640,0),(0,269090077735387)]),((579,209,2,0),[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-4726323165358267),(-1359848396685640,0),(0,1076360310941548)]),((579,226,1,0),[(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-5862373104897074),(-5439393586742557,0),(0,2152720621883097)]),((579,226,2,0),[(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4811219260925933),(-5439393586742557,0),(0,2152720621883097)]),((579,242,2,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,-1930404209301639),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((579,242,3,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,-563534340508959),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((579,245,2,0),[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,3537118876014220),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3500854075074035),(-1359848396685640,0),(0,1076360310941548)]),((579,245,4,0),[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-4305441243766195,-2354628162105192),(-1359848396685640,0),(0,1076360310941548)]),((579,249,2,0),[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2993789829860718),(-679924198342820,0),(0,1076360310941548)]),((579,249,3,0),[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2293208430675083),(-679924198342820,0),(0,1076360310941548)]),((579,253,2,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,-1531833480551529),(-2719696793371279,0),(0,2152720621883097)]),((579,253,3,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,-280740709827409),(-2719696793371279,0),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0579.rows batchQueries = true := by native_decide
theorem linksP579L184S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P579L184S0O0.localLedger k = some b → Target0579.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P579L184S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP579L184S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P579L184S2O0.localLedger k = some b → Target0579.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P579L184S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP579L209S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P579L209S0O0.localLedger k = some b → Target0579.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P579L209S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP579L209S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P579L209S2O0.localLedger k = some b → Target0579.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P579L209S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP579L226S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P579L226S1O0.localLedger k = some b → Target0579.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P579L226S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP579L226S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P579L226S2O0.localLedger k = some b → Target0579.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P579L226S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP579L242S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P579L242S2O0.localLedger k = some b → Target0579.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P579L242S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP579L242S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P579L242S3O0.localLedger k = some b → Target0579.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P579L242S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP579L245S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P579L245S2O0.localLedger k = some b → Target0579.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P579L245S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP579L245S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P579L245S4O0.localLedger k = some b → Target0579.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P579L245S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP579L249S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P579L249S2O0.localLedger k = some b → Target0579.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P579L249S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP579L249S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P579L249S3O0.localLedger k = some b → Target0579.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P579L249S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP579L253S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P579L253S2O0.localLedger k = some b → Target0579.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P579L253S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP579L253S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P579L253S3O0.localLedger k = some b → Target0579.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P579L253S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0579Block0000
