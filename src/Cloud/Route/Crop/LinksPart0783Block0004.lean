import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0004
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,632,1,0),[(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(6408968866775538,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,14512305764366438),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,632,2,0),[(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(6394192736542120,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,14512305764366438),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,632,3,0),[(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(6379415885732762,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,14512305764366438),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,632,6,0),[(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,13629585825883013),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,632,7,0),[(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,13611247888776300),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((783,647,0,0),[(4716158501352293,9432317002704587),(437718460906759741,438602740625763297),(7074237752028440,7516377611530217),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-19037877553598949,-17678029156913310),(10763603109415485,12897523184438147),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]),((783,647,2,0),[(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-19037877553598949,-17678029156913310),(8610882487532388,9710428770507521),(-19037877553598949,-17678029156913310),(11838719706283939,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]),((783,659,3,0),[(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(11185211371555461,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]),((783,659,5,0),[(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10076343718215583),(-16318180760227671,-13598483966856393),(11786484435789905,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]),((783,660,0,0),[(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,7958517471031995),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,13732052445180887),(-6799241983428197,-5439393586742557),(187090337160076,2152720621883097)]),((783,660,1,0),[(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,14745732737372603),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((783,660,2,0),[(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,14703045098088594),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((783,660,6,0),[(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(44958174072143,2152720621883097)]),((783,660,8,0),[(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10535784378953292),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(608601321548100,2152720621883097)]),((783,688,8,0),[(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-19037877553598949,-16805266316918030),(12916323731298582,14126713328878499),(-17678029156913310,-16318180760227671),(13442394608091283,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]),((783,688,11,0),[(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-16318180760227671,-13598483966856393),(10763603109415485,12805269287943269),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L632S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L632S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L632S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L632S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L632S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L632S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L632S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L632S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L632S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L632S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L632S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L632S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L632S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L632S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L632S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L647S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L647S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L647S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L647S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L647S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L647S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L659S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L659S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L659S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L659S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L659S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L659S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L660S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L660S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L660S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L660S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L660S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L660S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L660S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L660S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L660S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L660S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L660S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L660S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L660S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L660S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L660S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L688S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L688S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L688S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP783L688S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L688S11O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L688S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0004
