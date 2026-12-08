import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0655Block0004
import Cloud.Route.Crop.Target0655
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0655Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((655,3908,5,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-13598483966856393,-10878787173485114),(0,5658706638804514),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,0),(8610882487532388,14797039906055429)]),((655,3936,0,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-19037877553598949,-17678029156913310),(2152720621883097,2690900777353871),(-21757574346970227,-16318180760227671),(0,3408976319220035),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((655,3936,7,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,3882383903410116),(-5439393586742557,0),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0655.rows batchQueries = true := by native_decide
theorem linksP655L3908S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3908S5O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3908S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP655L3936S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3936S0O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3936S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP655L3936S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3936S7O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3936S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0655Block0004
