import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0017
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0017
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,2707,5,0),[(63078619955586927,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(17678029156913308,18017991256084717),(-6996342021120067,-6458161865649292),(8159090380113834,8839014578456653),(-9582317574067489,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]),((369,2707,6,0),[(63078619955586927,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(17678029156913308,18017991256084717),(-6996342021120067,-6458161865649292),(8159090380113834,8839014578456653),(-9640322496116141,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]),((369,2708,0,0),[(63373379861921445,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(18017991256084717,18187972305670422),(-6996342021120067,-6458161865649292),(8839014578456653,9518938776799473),(-9269507632013500,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]),((369,2708,1,0),[(63373379861921445,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(18017991256084717,18187972305670422),(-6996342021120067,-6458161865649292),(8839014578456653,9518938776799473),(-9211815439922973,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]),((369,2708,2,0),[(62489100142917890,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(18017991256084717,18357953355256127),(-6996342021120067,-6458161865649292),(8159090380113834,8839014578456653),(-9622803853853640,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]),((369,2708,3,0),[(62489100142917890,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(18017991256084717,18357953355256127),(-6996342021120067,-6458161865649292),(8839014578456653,9518938776799473),(-9622494726775217,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]),((369,2708,6,0),[(62489100142917890,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(18017991256084717,18357953355256127),(-6996342021120067,-6458161865649292),(9518938776799473,10198862975142293),(-9612390090363278,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]),((369,2713,4,0),[(62489100142917890,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10154647264504718,-9687242798473938),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]),((369,2713,5,0),[(62489100142917890,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10389054220789800,-9687242798473938),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]),((369,2713,6,0),[(62489100142917890,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10307418731352351,-9687242798473938),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]),((369,2720,0,0),[(62783860049252408,63078619955586927),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,17848010206499012),(-6458161865649292,-5919981710178518),(8839014578456653,9518938776799473),(-8868515768103716,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2720,1,0),[(62783860049252408,63078619955586927),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,17848010206499012),(-6458161865649292,-5919981710178518),(8159090380113834,8839014578456653),(-8879714238793150,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2720,2,0),[(62489100142917890,63078619955586927),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-5387977611092733),(8159090380113834,9518938776799473),(-9184233234077135,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2720,3,0),[(62489100142917890,63078619955586927),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-5507160871631466),(8159090380113834,9518938776799473),(-9020861374570584,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2720,4,0),[(62489100142917890,63078619955586927),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-5415022267287048),(8159090380113834,9518938776799473),(-9180759337468567,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2720,5,0),[(62489100142917890,63078619955586927),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,17946012249860289),(-6458161865649292,-6228893336395054),(9518938776799473,10230751613023816),(-8853731711534954,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1150719424533047)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L2707S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2707S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2707S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L2707S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2707S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2707S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L2708S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2708S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2708S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L2708S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2708S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2708S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L2708S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2708S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2708S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L2708S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2708S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2708S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L2708S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2708S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2708S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L2713S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2713S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2713S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L2713S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2713S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2713S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L2713S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2713S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2713S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L2720S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2720S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2720S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L2720S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2720S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2720S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L2720S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2720S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2720S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L2720S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2720S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2720S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L2720S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2720S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2720S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L2720S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2720S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2720S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0017
