import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0655Block0000
import Cloud.Route.Crop.Target0655
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0655Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((655,1118,0,0),[(4716158501352293,7074237752028440),(311266461089251372,318340698841279812),(224607048626902978,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12497038605990390),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((655,1118,1,0),[(4716158501352293,7074237752028440),(311266461089251372,318340698841279812),(224607048626902978,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-19037877553598949),(8949940128790633,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((655,1118,3,0),[(4716158501352293,9432317002704587),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(5371822298509430,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,14069269014911463),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((655,1118,4,0),[(4716158501352293,9432317002704587),(318340698841279812,325414936593308252),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(5033815977548198,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15132953674485799),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((655,1581,2,0),[(4716158501352293,9432317002704587),(311266461089251372,318340698841279812),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(612205642401878,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,9501580642827693),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((655,1581,3,0),[(4716158501352293,9432317002704587),(318340698841279812,325414936593308252),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,11024561127375723),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((655,1581,5,0),[(4716158501352293,9432317002704587),(318340698841279812,325414936593308252),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,11456566579759431),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((655,1581,6,0),[(4716158501352293,9432317002704587),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,11757260757951883),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((655,1615,0,0),[(0,9432317002704587),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,15595177920081194),(-5439393586742557,-2719696793371279),(6458161865649291,7534522176590839)]),((655,1615,1,0),[(0,9432317002704587),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(7534522176590839,8610882487532388),(-21757574346970227,-19037877553598949),(12916323731298582,15392172942701901),(-5439393586742557,-2719696793371279),(6458161865649291,7534522176590839)]),((655,1615,2,0),[(0,9432317002704587),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15671313253365728),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]),((655,1764,0,0),[(0,4716158501352293),(311266461089251372,318340698841279812),(222838489188895868,226375608064910089),(-22097536446141637,-21757574346970227),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,16743520164586930),(-2719696793371279,-2039772595028460),(4305441243766194,8610882487532388)]),((655,1872,0,0),[(4716158501352293,9432317002704587),(318340698841279812,325414936593308252),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(968562870836748,4305441243766194),(-24477271140341506,-21757574346970227),(8610882487532388,11002719750046886),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485)]),((655,1872,1,0),[(4716158501352293,9432317002704587),(325414936593308252,332489174345336692),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-27196967933712784,-21757574346970227),(8610882487532388,12498382480119197),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0655.rows batchQueries = true := by native_decide
theorem linksP655L1118S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L1118S0O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L1118S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP655L1118S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L1118S1O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L1118S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP655L1118S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L1118S3O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L1118S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP655L1118S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L1118S4O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L1118S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP655L1118S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L1118S5O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L1118S5O0.localLedger at h
  simp at h
theorem linksP655L1581S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L1581S2O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L1581S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP655L1581S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L1581S3O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L1581S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP655L1581S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L1581S4O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L1581S4O0.localLedger at h
  simp at h
theorem linksP655L1581S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L1581S5O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L1581S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP655L1581S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L1581S6O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L1581S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP655L1615S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L1615S0O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L1615S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP655L1615S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L1615S1O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L1615S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP655L1615S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L1615S2O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L1615S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP655L1764S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L1764S0O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L1764S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP655L1872S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L1872S0O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L1872S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP655L1872S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P655L1872S1O0.localLedger k = some b → Target0655.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P655L1872S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0655Block0000
