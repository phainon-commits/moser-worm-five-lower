import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0655Block0001
import Cloud.Route.Crop.Target0655
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0655Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((655,2245,0,0),[(4716158501352293,5895198126690366),(325414936593308252,332489174345336692),(224607048626902978,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,6886796463783906),(-13598483966856393,-10878787173485114),(5783988854102616,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((655,2687,0,0),[(0,4716158501352293),(311266461089251372,318340698841279812),(223722768907899423,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11301783264886259),(-13598483966856393,-10878787173485114),(12916323731298582,17121388746569944),(-2719696793371279,0),(3767261088295419,4305441243766194)]),((655,3141,2,0),[(4716158501352293,9432317002704587),(282969510081137611,297117985585194491),(222838489188895868,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,13876611508036016),(-5439393586742557,0),(6458161865649291,8610882487532388)]),((655,3141,3,0),[(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16488579676304801),(-5439393586742557,0),(6458161865649291,8610882487532388)]),((655,3141,4,0),[(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16488564544210053),(-5439393586742557,0),(6458161865649291,8610882487532388)]),((655,3141,8,0),[(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-5439393586742557,0),(6458161865649291,8610882487532388)]),((655,3141,9,0),[(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(227260284108399,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-5439393586742557,0),(6458161865649291,8610882487532388)]),((655,3141,11,0),[(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(1663608085072449,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]),((655,3141,12,0),[(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,16649649295681841),(-5439393586742557,0),(6458161865649291,8610882487532388)]),((655,3141,13,0),[(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,16649649295681841),(-5439393586742557,0),(6458161865649291,8610882487532388)]),((655,3187,0,0),[(4716158501352293,7074237752028440),(311266461089251372,318340698841279812),(224607048626902978,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,17111967216149485),(-5439393586742557,0),(6458161865649291,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0655.rows batchQueries = true := by native_decide
theorem linksP655L2245S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L2245S0O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L2245S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP655L2245S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L2245S3O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L2245S3O0.localLedger at h
  simp at h
theorem linksP655L2687S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L2687S0O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L2687S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP655L2687S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L2687S1O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L2687S1O0.localLedger at h
  simp at h
theorem linksP655L2687S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L2687S2O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L2687S2O0.localLedger at h
  simp at h
theorem linksP655L3141S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3141S0O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3141S0O0.localLedger at h
  simp at h
theorem linksP655L3141S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3141S1O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3141S1O0.localLedger at h
  simp at h
theorem linksP655L3141S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3141S2O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3141S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP655L3141S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3141S3O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3141S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP655L3141S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3141S4O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3141S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP655L3141S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3141S8O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3141S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP655L3141S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3141S9O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3141S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP655L3141S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3141S11O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3141S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP655L3141S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3141S12O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3141S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP655L3141S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3141S13O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3141S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP655L3187S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L3187S0O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L3187S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0655Block0001
