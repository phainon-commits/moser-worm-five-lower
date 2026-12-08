import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0018
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0018
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,2720,6,0),[(62489100142917890,63078619955586927),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,17946012249860289),(-6458161865649292,-6228893336395054),(9518938776799473,10230751613023816),(-8853731711534954,-8610882487532389),(4079545190056917,5186549253870991),(-2152720621883098,-1076360310941549)]),((369,2722,1,0),[(63078619955586927,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-6189071787913905),(8839014578456653,9518938776799473),(-8974255243322792,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2722,2,0),[(63078619955586927,63668139768255964),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-6189071787913905),(8159090380113834,8839014578456653),(-9130389638084174,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2722,3,0),[(63078619955586927,63668139768255964),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-6189071787913905),(8839014578456653,9518938776799473),(-9118638485648469,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2722,4,0),[(63078619955586927,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-6189071787913905),(8159090380113834,8839014578456653),(-8985026412479582,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2722,5,0),[(63078619955586927,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-6189071787913905),(8839014578456653,9518938776799473),(-8974255243322792,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2722,6,0),[(63078619955586927,63668139768255964),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-6189071787913905),(8159090380113834,8839014578456653),(-9130389638084174,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2722,7,0),[(63078619955586927,63668139768255964),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-6189071787913905),(8839014578456653,9518938776799473),(-9118638485648469,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2759,0,0),[(64847179393594037,66026219018932111),(208690013684838987,210458573122846097),(5747818173523107,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,8839014578456653),(-9206733217815478,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]),((369,2759,1,0),[(64847179393594037,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5407005859950329),(8839014578456653,9518938776799473),(-9439859710654506,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2759,2,0),[(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5464148973174286),(8159090380113834,8839014578456653),(-9573496283405366,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2759,3,0),[(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8839014578456653,9518938776799473),(-9626323146746452,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2759,4,0),[(64847179393594037,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10198862975142293),(-9492509312314258,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2759,5,0),[(64847179393594037,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(10198862975142293,10878787173485113),(-9545082532924331,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2759,6,0),[(64847179393594037,66026219018932111),(210458573122846097,212227132560853208),(5305678314021330,6189958033024885),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10198862975142293),(-9678896367356524,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2765,0,0),[(64257659580925000,64847179393594037),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(18357953355256127,18697915454427537),(-6458161865649292,-5919981710178518),(8839014578456653,9518938776799473),(-9014535438389994,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L2720S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2720S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2720S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L2722S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2722S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2722S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L2722S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2722S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2722S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L2722S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2722S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2722S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L2722S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2722S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2722S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L2722S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2722S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2722S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L2722S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2722S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2722S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L2722S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2722S7O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2722S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L2759S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2759S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2759S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L2759S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2759S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2759S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L2759S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2759S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2759S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L2759S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2759S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2759S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L2759S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2759S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2759S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L2759S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2759S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2759S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L2759S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2759S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2759S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L2765S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2765S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2765S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0018
