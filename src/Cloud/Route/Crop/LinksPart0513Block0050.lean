import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0050
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0050
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,10199,15,0),[(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(0,3537118876014220),(-1359848396685640,-679924198342820),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5467615664023451),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,10267,3,0),[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,-2039772595028460),(-5209529861761567,-4305441243766195),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((513,10376,1,0),[(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,-13695266322848),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]),((513,10478,2,0),[(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-4222489982661613,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-935230468986684),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((513,10478,3,0),[(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-3977256372872333,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-1334944031178235),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((513,10478,4,0),[(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-3602909966085893,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1728789222911338),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((513,10481,0,0),[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(-21077650148627408,-20397725950284588),(-2992140431533191,-2152720621883098),(-20397725950284588,-19037877553598949),(-4305441243766195,-3280400351298457),(-4079545190056918,-2719696793371279),(-2152720621883098,-777662848679887)]),((513,10481,1,0),[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(-21077650148627408,-20397725950284588),(-2933787471305337,-2152720621883098),(-20397725950284588,-19037877553598949),(-4305441243766195,-3334973170143082),(-5439393586742557,-4079545190056918),(-2152720621883098,-653083915499594)]),((513,10481,2,0),[(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-3674963236668179,-2152720621883098),(-19037877553598949,-17678029156913310),(-4305441243766195,-2568064196797415),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,10481,3,0),[(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-4133651616124132,-2152720621883098),(-17678029156913310,-16318180760227671),(-4305441243766195,-2179693220483374),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,11093,0,0),[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-3229080932824647,-2959990855089260),(-4079545190056918,-2719696793371279),(-4305441243766195,-2775530259823596),(-1359848396685640,0),(-2152720621883098,0)]),((513,11230,1,0),[(66026219018932111,68384298269608258),(332489174345336692,339563412097365133),(0,7074237752028440),(-13598483966856393,-12238635570170754),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-4305441243766195,-249098779133474),(-2719696793371279,0),(-4305441243766195,0)]),((513,11230,2,0),[(66026219018932111,68384298269608258),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-4305441243766195,-485464260824506),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((513,11230,3,0),[(66026219018932111,68384298269608258),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-4305441243766195,-249098779133474),(-2719696793371279,0),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L10199S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L10199S15O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L10199S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L10267S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L10267S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L10267S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L10376S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L10376S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L10376S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L10478S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L10478S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L10478S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L10478S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L10478S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L10478S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L10478S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L10478S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L10478S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L10481S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L10481S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L10481S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L10481S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L10481S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L10481S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L10481S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L10481S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L10481S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L10481S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L10481S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L10481S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L11093S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L11093S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L11093S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L11230S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L11230S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L11230S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L11230S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L11230S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L11230S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L11230S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L11230S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L11230S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0050
