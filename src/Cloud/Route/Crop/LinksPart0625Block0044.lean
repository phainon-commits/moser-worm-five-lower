import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0044
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0044
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,6487,10,0),[(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(6799241983428195,8159090380113834),(-5789482525072068,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,6487,13,0),[(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(6799241983428195,8159090380113834),(-5789482525072068,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,6499,6,0),[(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(8159090380113834,8839014578456653),(-5847915469229305,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,6500,2,0),[(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(8839014578456653,9518938776799473),(-5906348413386542,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,6505,3,0),[(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(8159090380113834,8839014578456653),(-5813068416752563,-5381801554707744),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,6547,3,0),[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5154765369716801,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,6563,4,0),[(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(5305678314021330,7074237752028440),(5439393586742556,6799241983428195),(-5261664251623948,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,6564,5,0),[(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(5305678314021330,7074237752028440),(5439393586742556,6799241983428195),(-5261664972199889,-4305441243766195),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,6564,13,0),[(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(5305678314021330,7074237752028440),(6799241983428195,8159090380113834),(-5313033389837647,-4305441243766195),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-1076360310941549,0)]),((625,6595,3,0),[(64847179393594037,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(5099431487571146,5439393586742556),(-6335786453694679,-5919981710178518),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,6679,2,0),[(61310060517579817,62489100142917890),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(8159090380113834,8839014578456653),(-5845206824269419,-5381801554707744),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,6680,2,0),[(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(8159090380113834,8839014578456653),(-5810359771792677,-5381801554707744),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,6728,1,0),[(61310060517579817,62489100142917890),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(4759469388399736,5099431487571146),(-5129053058436248,-4843621399236970),(0,339962099171409),(-5381801554707744,-4843621399236970),(679924198342819,1359848396685639),(-1976802814678602,-1076360310941549)]),((625,6735,1,0),[(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(0,339962099171409),(-5381801554707744,-4852480880423931),(0,679924198342819),(-1076360310941549,-267327188697249)]),((625,6735,2,0),[(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(0,339962099171409),(-5381801554707744,-4945394103904257),(679924198342819,1359848396685639),(-1076360310941549,-388110127823624)]),((625,6738,1,0),[(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(0,339962099171409),(-5381801554707744,-4919551368378494),(0,679924198342819),(-1076360310941549,-359984607718740)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L6487S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6487S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6487S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L6487S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6487S13O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6487S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L6499S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6499S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6499S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L6500S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6500S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6500S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L6505S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6505S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6505S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L6547S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6547S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6547S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L6563S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6563S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6563S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L6564S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6564S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6564S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L6564S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6564S13O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6564S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L6595S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6595S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6595S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L6679S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6679S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6679S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L6680S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6680S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6680S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L6728S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6728S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6728S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L6735S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6735S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6735S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L6735S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6735S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6735S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L6738S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6738S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6738S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0044
