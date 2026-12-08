import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0023
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0023
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,3958,5,0),[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-8010327837510503,-7534522176590841),(9518938776799473,10198862975142293),(-11839963420357035,-10848316899270235),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]),((625,3958,6,0),[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-8010328558086444,-7534522176590841),(10198862975142293,10878787173485113),(-11839963420357035,-10850724343487042),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]),((625,3985,0,0),[(65436699206263074,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(11558711371827932,12238635570170752),(-8377970726323594,-7534522176590841),(7479166181771014,8159090380113834),(-8879972565267777,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((625,4060,0,0),[(60131020892241743,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-11526999995627744,-10763603109415486),(2719696793371278,4079545190056917),(-2421810699618486,-2152720621883098)]),((625,4086,0,0),[(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(5439393586742556,8159090380113834),(-12869280210454981,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]),((625,4086,1,0),[(58951981266903670,61310060517579817),(314803579965265592,318340698841279812),(0,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12083031699445475,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((625,4098,0,0),[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-6189071787913905),(5439393586742556,8159090380113834),(-12468838866563647,-10763603109415486),(0,2719696793371278),(-2690900777353873,-2152720621883098)]),((625,4098,3,0),[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12570724701653575,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]),((625,4098,4,0),[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12837690881804694,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]),((625,4109,0,0),[(66026219018932111,70742377520284405),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7243982354550213,-6458161865649292),(4589488338814031,4759469388399736),(-10898148148283180,-10763603109415486),(1359848396685639,2719696793371278),(-3703557131134309,-2152720621883098)]),((625,4109,1,0),[(66026219018932111,70742377520284405),(312150740808254927,313035020527258482),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7243982354550213,-6458161865649292),(4589488338814031,4759469388399736),(-10898148148283180,-10763603109415486),(0,1359848396685639),(-3442975253814951,-2152720621883098)]),((625,4109,2,0),[(66026219018932111,70742377520284405),(311266461089251372,312150740808254927),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7256949118597338,-6458161865649292),(4589488338814031,4759469388399736),(-10898148148283180,-10763603109415486),(0,1359848396685639),(-3241587248845869,-2152720621883098)]),((625,4128,0,0),[(66026219018932111,68384298269608258),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8371969769892116,-7534522176590841),(9518938776799473,10878787173485113),(-11974508459224729,-11839963420357035),(2549715743785573,2719696793371278),(-3229080932824647,-2152720621883098)]),((625,4129,0,0),[(66026219018932111,68384298269608258),(314803579965265592,316572139403272702),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8591569611178343,-7534522176590841),(9518938776799473,10878787173485113),(-11974508459224729,-11839963420357035),(2549715743785573,2719696793371278),(-3229080932824647,-2152720621883098)]),((625,4147,3,0),[(66026219018932111,68384298269608258),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-8264748069963679,-7534522176590841),(10198862975142293,10878787173485113),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((625,4157,0,0),[(66026219018932111,67205258644270184),(314803579965265592,316572139403272702),(5305678314021330,7074237752028440),(18017991256084717,18102981780877569),(-6458161865649292,-5465407819342129),(10708806123899408,10878787173485113),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L3958S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3958S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3958S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L3958S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3958S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3958S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L3985S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L3985S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L3985S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L4060S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4060S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4060S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L4086S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4086S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4086S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L4086S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4086S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4086S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L4098S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4098S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4098S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L4098S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4098S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4098S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L4098S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4098S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4098S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L4109S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4109S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4109S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L4109S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4109S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4109S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L4109S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4109S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4109S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L4128S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4128S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4128S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L4129S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4129S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4129S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L4147S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4147S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4147S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L4157S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4157S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4157S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0023
