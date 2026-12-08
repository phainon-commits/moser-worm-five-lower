import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0398Block0000
import Cloud.Route.Crop.Target0398
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0398Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((398,200,0,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-24477271140341506,-21757574346970227),(5381801554707742,6458161865649291),(-19037877553598949,-16318180760227671),(6045197632490105,8610882487532388),(-6119317785085377,-5439393586742557),(4305441243766194,8525505047236550)]),((398,417,0,0),[(0,2358079250676146),(120262041784483484,127336279536511924),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,11368454553769853),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485)]),((398,417,1,0),[(0,2358079250676146),(120262041784483484,127336279536511924),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,11368454553769853),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485)]),((398,417,2,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,11575764251816972),(-21757574346970227,-16318180760227671),(12916323731298582,15573735741823327),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]),((398,618,7,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4367345922804178,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((398,618,8,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(6484630781667243,8610882487532388),(-16318180760227671,-11394375832073116),(10455690201452313,12877835608595105),(-8159090380113836,-5439393586742557),(5298996570519057,8610882487532388)]),((398,669,0,0),[(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,7080495202893201),(-19037877553598949,-16318180760227671),(5214590466590850,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((398,669,3,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,7426211686416490),(-21757574346970227,-16318180760227671),(4667344745214164,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((398,669,4,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8599114761850055),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((398,669,8,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(4794978199805724,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((398,669,10,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(4473163940800755,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((398,669,11,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(219301370312881648,226375608064910089),(-21757574346970227,-19037877553598949),(5529701928198410,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12662140568329792),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((398,716,0,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-21757574346970227,-19037877553598949),(10763603109415485,11301783264886259),(-19037877553598949,-16318180760227671),(9612846214933537,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]),((398,716,1,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(10763603109415485,11964953802399284),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]),((398,732,0,0),[(0,1179039625338073),(123799160660497704,127336279536511924),(223722768907899423,224607048626902978),(-21757574346970227,-20397725950284588),(8610882487532388,10293484233817296),(-19037877553598949,-16318180760227671),(8636407449068443,10763603109415485),(-6799241983428197,-5439393586742557),(4554761960289305,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0398.rows batchQueries = true := by native_decide
theorem linksP398L200S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L200S0O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L200S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP398L417S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L417S0O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L417S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP398L417S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L417S1O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L417S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP398L417S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L417S2O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L417S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP398L618S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L618S7O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L618S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP398L618S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L618S8O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L618S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP398L669S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L669S0O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L669S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP398L669S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L669S3O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L669S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP398L669S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L669S4O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L669S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP398L669S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L669S8O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L669S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP398L669S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L669S10O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L669S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP398L669S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L669S11O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L669S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP398L669S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L669S12O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L669S12O0.localLedger at h
  simp at h
theorem linksP398L716S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L716S0O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L716S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP398L716S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L716S1O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L716S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP398L732S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L732S0O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L732S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0398Block0000
