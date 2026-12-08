import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0015
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0015
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,1333,1,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,12379916066049770),(-19037877553598949,-17057171018763341),(10763603109415485,11767504465520315),(-13598483966856393,-12238635570170754),(13714058222797734,14941261018794521),(-6119317785085377,-5439393586742557),(1299070878562393,2152720621883097)]),((527,1333,2,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,12379916066049770),(-19037877553598949,-16318180760227671),(10763603109415485,11844140599083413),(-12238635570170754,-10878787173485114),(13016411729417264,15017902916965142),(-6119317785085377,-5439393586742557),(555665651240017,2152720621883097)]),((527,1333,3,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(10611356628042660,12379916066049770),(-19037877553598949,-16318180760227671),(10763603109415485,11936654623492768),(-13598483966856393,-12238635570170754),(12916323731298582,15000289879254451),(-6119317785085377,-5439393586742557),(452207519448182,2152720621883097)]),((527,1333,4,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(10611356628042660,12379916066049770),(-19037877553598949,-16318180760227671),(10763603109415485,11972271971649776),(-12238635570170754,-10878787173485114),(12916323731298582,15052529473204127),(-6119317785085377,-5439393586742557),(33186124934167,2152720621883097)]),((527,1384,0,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,11142488424050374),(-19037877553598949,-16318180760227671),(12916323731298582,14536440014337561),(-8839014578456656,-8159090380113836),(2152720621883097,4305441243766194)]),((527,1384,1,0),[(0,4716158501352293),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10687585950585174),(-13598483966856393,-10878787173485114),(12916323731298582,13876619434371360),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]),((527,1439,0,0),[(0,4716158501352293),(313919300246262037,314803579965265592),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,9365793150894800),(-16318180760227671,-13598483966856393),(11432167878418188,12608746611723628),(-7139204082599607,-6799241983428197),(2152720621883097,4305441243766194)]),((527,1439,2,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,14995168746046175),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((527,1439,3,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,16310119677182647),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((527,1439,4,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(9213459073642978,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15420387814223392),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((527,1439,7,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,16310177323257878),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((527,1439,8,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(9162825643464406,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15564652882094847),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((527,1439,9,0),[(0,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,16310178043833818),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((527,1439,10,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9114348176499450,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15564652882094847),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]),((527,1644,0,0),[(0,4716158501352293),(325414936593308252,332489174345336692),(0,7074237752028440),(-21757574346970227,-19037877553598949),(5381801554707742,6458161865649291),(-16318180760227671,-13598483966856393),(8610882487532388,12730043321495493),(-8159090380113836,-6799241983428197),(4305441243766194,4843621399236968)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L1333S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1333S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1333S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L1333S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1333S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1333S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L1333S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1333S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1333S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L1333S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1333S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1333S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L1384S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1384S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1384S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L1384S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1384S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1384S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L1439S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1439S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1439S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L1439S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1439S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1439S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L1439S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1439S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1439S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L1439S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1439S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1439S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L1439S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1439S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1439S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L1439S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1439S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1439S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L1439S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1439S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1439S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L1439S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1439S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1439S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L1644S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1644S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1644S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP527L1748S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L1748S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L1748S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0015
