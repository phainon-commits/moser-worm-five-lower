import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0016
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0016
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,2692,0,0),[(63078619955586927,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7479166181771014,8159090380113834),(-9207495587160400,-8610882487532389),(4079545190056917,4419507289228326),(-2152720621883098,-1076360310941549)]),((369,2692,1,0),[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-6458161865649292,-5919981710178518),(6799241983428195,7479166181771014),(-9380113156557958,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2692,2,0),[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-6458161865649292,-5919981710178518),(7479166181771014,8159090380113834),(-9429241303597077,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2692,3,0),[(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(7479166181771014,8159090380113834),(-9676756977389538,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2692,4,0),[(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-6458161865649292,-5919981710178518),(7479166181771014,8159090380113834),(-9609246938111344,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2694,0,0),[(62489100142917890,63668139768255964),(205152894808824767,206921454246831877),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-6458161865649292,-6189071787913905),(8159090380113834,9518938776799473),(-8989108475181830,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2694,1,0),[(62489100142917890,63668139768255964),(205152894808824767,206921454246831877),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(8159090380113834,9518938776799473),(-9284389686910153,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2694,2,0),[(61310060517579817,63668139768255964),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9435349625843672,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2694,3,0),[(61310060517579817,63668139768255964),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9549358430554541,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2694,4,0),[(61310060517579817,63668139768255964),(205152894808824767,206921454246831877),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5398397859766558),(8159090380113834,9518938776799473),(-9319760598095551,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2694,5,0),[(61310060517579817,63668139768255964),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9482222370189404,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2694,6,0),[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9574631190511464,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,2694,10,0),[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9655564838982984,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2694,11,0),[(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9685714456904393,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,2705,2,0),[(62489100142917890,63078619955586927),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6996342021120067,-6458161865649292),(8839014578456653,9518938776799473),(-9558949296320989,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]),((369,2707,2,0),[(63078619955586927,63668139768255964),(208690013684838987,209574293403842542),(5305678314021330,7074237752028440),(17678029156913308,17763019681706160),(-6996342021120067,-6458161865649292),(8159090380113834,8839014578456653),(-9600651908294500,-9149062643003164),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L2692S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2692S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2692S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L2692S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2692S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2692S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L2692S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2692S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2692S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L2692S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2692S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2692S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L2692S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2692S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2692S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L2694S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2694S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2694S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L2694S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2694S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2694S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L2694S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2694S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2694S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L2694S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2694S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2694S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L2694S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2694S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2694S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L2694S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2694S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2694S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L2694S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2694S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2694S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L2694S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2694S10O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2694S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L2694S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2694S11O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2694S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L2705S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2705S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2705S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L2707S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2707S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2707S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0016
