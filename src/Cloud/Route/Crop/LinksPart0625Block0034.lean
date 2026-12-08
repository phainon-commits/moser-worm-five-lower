import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0034
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0034
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,5190,0,0),[(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(4421398595017775,5305678314021330),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-11617620346465783,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,5190,1,0),[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-11867977971767100,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,5190,2,0),[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-12147082253633908,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,5190,3,0),[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-12134288427812474,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,5190,4,0),[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-10763603109415486,-9444859787104797),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,5190,5,0),[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-10763603109415486,-9427561641080052),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,5190,6,0),[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-10763603109415486,-9020769861426154),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,5190,7,0),[(63668139768255964,66026219018932111),(318340698841279812,321877817717294032),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-12147761756745686,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,5193,3,0),[(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8839014578456653,9178976677628063),(-10763603109415486,-9736840761026183),(4759469388399736,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,5195,2,0),[(63668139768255964,66026219018932111),(313035020527258482,313919300246262037),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5929399637719274),(9178976677628063,9518938776799473),(-11839963420357035,-11301783264886261),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,5195,10,0),[(63668139768255964,66026219018932111),(313035020527258482,313919300246262037),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9178976677628063,9518938776799473),(-10763603109415486,-9743542837847650),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]),((625,5197,3,0),[(63668139768255964,64847179393594037),(313919300246262037,314803579965265592),(5305678314021330,6189958033024885),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(9178976677628063,9518938776799473),(-11253639424581699,-10763603109415486),(2719696793371278,3399620991714097),(-1614540466412324,-1076360310941549)]),((625,5197,9,0),[(63668139768255964,64847179393594037),(313919300246262037,314803579965265592),(5305678314021330,6189958033024885),(17678029156913308,18017991256084717),(-6458161865649292,-5931592350305848),(9178976677628063,9518938776799473),(-11294594799305037,-10763603109415486),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]),((625,5205,0,0),[(63668139768255964,64847179393594037),(315687859684269147,316572139403272702),(6189958033024885,7074237752028440),(17763019681706160,17848010206499012),(-6339108308779827,-5919981710178518),(9348957727213768,9518938776799473),(-10225422953944712,-9759834339283685),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]),((625,5205,1,0),[(63668139768255964,64847179393594037),(315687859684269147,316572139403272702),(6189958033024885,7074237752028440),(17678029156913308,17763019681706160),(-6371220054986889,-5919981710178518),(9348957727213768,9518938776799473),(-10225422953944712,-9731666305198319),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]),((625,5205,2,0),[(63668139768255964,64847179393594037),(315687859684269147,316572139403272702),(6189958033024885,7074237752028440),(17678029156913308,17763019681706160),(-6365590195164706,-5919981710178518),(9178976677628063,9348957727213768),(-10225422953944712,-9736182875192616),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L5190S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5190S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5190S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L5190S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5190S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5190S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L5190S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5190S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5190S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L5190S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5190S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5190S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L5190S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5190S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5190S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L5190S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5190S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5190S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L5190S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5190S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5190S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L5190S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5190S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5190S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L5193S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5193S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5193S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L5195S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5195S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5195S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L5195S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5195S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5195S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L5197S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5197S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5197S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L5197S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5197S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5197S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L5205S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5205S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5205S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L5205S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5205S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5205S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L5205S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5205S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5205S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0034
