import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0641Block0000
import Cloud.Route.Crop.Target0641
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0641Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((641,507,0,0),[(57772941641565597,58951981266903670),(337794852659358022,339563412097365133),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-6996342021120067,-6458161865649292),(-10878787173485114,-8159090380113836),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4020800056373512,0)]),((641,567,0,0),[(68384298269608258,70742377520284405),(338679132378361577,339563412097365133),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(-6996342021120067,-6458161865649292),(-10097571885419157,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,0),(-4305441243766195,0)]),((641,567,1,0),[(68384298269608258,70742377520284405),(338679132378361577,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-6996342021120067,-6458161865649292),(-10878787173485114,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,0),(-4294589370104083,0)]),((641,813,0,0),[(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(-2719696793371279,0),(-6458161865649292,-5919981710178518),(-8159090380113836,-5439393586742557),(-6458161865649292,-4449044102348440),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((641,1039,0,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-2690900777353873,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-2195509141798759),(-5439393586742557,-2719696793371279),(-1642234361528920,0)]),((641,1039,1,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-3727155993181731,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-2026976517407210),(-5439393586742557,0),(-2152720621883098,0)]),((641,1039,2,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-66899711456693),(-5439393586742557,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0641.rows batchQueries = true := by native_decide
theorem linksP641L163S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L163S0O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L163S0O0.localLedger at h
  simp at h
theorem linksP641L163S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L163S1O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L163S1O0.localLedger at h
  simp at h
theorem linksP641L163S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L163S2O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L163S2O0.localLedger at h
  simp at h
theorem linksP641L163S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L163S3O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L163S3O0.localLedger at h
  simp at h
theorem linksP641L163S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L163S4O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L163S4O0.localLedger at h
  simp at h
theorem linksP641L163S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L163S5O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L163S5O0.localLedger at h
  simp at h
theorem linksP641L163S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L163S6O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L163S6O0.localLedger at h
  simp at h
theorem linksP641L163S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L163S7O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L163S7O0.localLedger at h
  simp at h
theorem linksP641L163S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L163S8O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L163S8O0.localLedger at h
  simp at h
theorem linksP641L507S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L507S0O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L507S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP641L567S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L567S0O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L567S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP641L567S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L567S1O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L567S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP641L813S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L813S0O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L813S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP641L1039S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L1039S0O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L1039S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP641L1039S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L1039S1O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L1039S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP641L1039S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P641L1039S2O0.localLedger k = some b → Target0641.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P641L1039S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0641Block0000
