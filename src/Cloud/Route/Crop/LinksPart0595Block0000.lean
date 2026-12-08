import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0595Block0000
import Cloud.Route.Crop.Target0595
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0595Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((595,94,3,0),[(56593902016227524,61310060517579817),(318340698841279812,325414936593308252),(0,3537118876014220),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,-1092338361843518),(0,2719696793371278),(0,2152720621883097)]),((595,137,0,0),[(63668139768255964,66026219018932111),(318340698841279812,325414936593308252),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-5631788803975704),(0,2719696793371278),(0,538180155470774)]),((595,152,2,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,-2035614061204537),(0,2719696793371278),(0,2152720621883097)]),((595,152,3,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,-817676430649148),(0,2719696793371278),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0595.rows batchQueries = true := by native_decide
theorem linksP595L94S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P595L94S3O0.localLedger k = some b → Target0595.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P595L94S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP595L137S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P595L137S0O0.localLedger k = some b → Target0595.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P595L137S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP595L152S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P595L152S2O0.localLedger k = some b → Target0595.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P595L152S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP595L152S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P595L152S3O0.localLedger k = some b → Target0595.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P595L152S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0595Block0000
