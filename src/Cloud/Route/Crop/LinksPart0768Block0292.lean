import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0292
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0292
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,36031,16,0),[(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-4134273473160680,-2152720621883098)]),((768,36044,3,0),[(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,5305678314021330),(-6459279884256787,-6119317785085377),(-6458161865649292,-5919981710178518),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,-86978560035361)]),((768,36062,1,0),[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6272692824355069,-5381801554707744),(-9858900875970885,-9518938776799475),(-6996342021120067,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]),((768,36073,51,0),[(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-6344869313423160,-5381801554707744),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((768,36073,67,0),[(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-6192110096366514,-5381801554707744),(-9518938776799475,-8159090380113836),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]),((768,36101,1,0),[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8495127006742040,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((768,36101,2,0),[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8437804470108928,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]),((768,36101,3,0),[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8470144638889091,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]),((768,36101,5,0),[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8569140243882158,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((768,36107,5,0),[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8564765627348115,-6458161865649292),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]),((768,36110,2,0),[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-7479166181771017,-6799241983428197),(-8216902548098435,-7534522176590841),(-9518938776799475,-9178976677628066),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,-171920051887271)]),((768,36110,7,0),[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(-8486939102331511,-7534522176590841),(-9518938776799475,-9178976677628066),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((768,36110,10,0),[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(-8541821048254558,-7534522176590841),(-9518938776799475,-9178976677628066),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-1076360310941549,0)]),((768,36119,0,0),[(71921417145622478,72510936958291515),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-7479166181771017,-7139204082599607),(-8097572290067865,-7534522176590841),(-9178976677628066,-8839014578456656),(-8610882487532389,-8341792409797002),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((768,36119,2,0),[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(-8501011950447118,-7534522176590841),(-9178976677628066,-8839014578456656),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((768,36119,5,0),[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(-8559013269616067,-7534522176590841),(-9178976677628066,-8839014578456656),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L36031S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36031S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36031S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L36044S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36044S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36044S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L36062S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36062S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36062S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L36073S51O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36073S51O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36073S51O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L36073S67O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36073S67O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36073S67O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L36101S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36101S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36101S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L36101S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36101S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36101S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L36101S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36101S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36101S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L36101S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36101S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36101S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L36107S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36107S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36107S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L36110S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36110S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36110S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L36110S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36110S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36110S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L36110S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36110S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36110S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L36119S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36119S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36119S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L36119S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36119S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36119S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L36119S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36119S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36119S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0292
