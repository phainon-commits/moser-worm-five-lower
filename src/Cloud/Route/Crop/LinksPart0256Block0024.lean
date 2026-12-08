import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0024
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0024
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,9066,0,0),[(63078619955586927,63668139768255964),(155633230544625685,159170349420639905),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-17678029156913310,-16318180760227671),(-15772237840151190,-15069044353181680),(-2719696793371279,-1359848396685640),(-2690900777353873,-2152720621883098)]),((256,9066,1,0),[(61310060517579817,63668139768255964),(155633230544625685,159170349420639905),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12931465193533772),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((256,9066,2,0),[(61310060517579817,63668139768255964),(155633230544625685,159170349420639905),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-16006780985289003,-15069044353181680),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((256,9066,3,0),[(61310060517579817,63668139768255964),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-15653688686439991,-15069044353181680),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((256,9123,0,0),[(63668139768255964,66026219018932111),(152096111668611465,155633230544625685),(6189958033024885,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16770185077260665,-15069044353181680),(-2719696793371279,-1359848396685640),(-3767261088295421,-3229080932824647)]),((256,9123,3,0),[(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16765574832394119,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]),((256,9123,4,0),[(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12554686842948553,-10763603109415486),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]),((256,9123,5,0),[(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17079823044025105,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]),((256,9123,6,0),[(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12545230004307016,-10763603109415486),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]),((256,9126,0,0),[(61310060517579817,63668139768255964),(155633230544625685,156517510263629240),(5305678314021330,7074237752028440),(-18357953355256130,-17678029156913310),(-12916323731298583,-11839963420357035),(-14958332363542032,-13598483966856393),(-15069044353181680,-13181511530028845),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((256,9126,1,0),[(61310060517579817,63668139768255964),(155633230544625685,156517510263629240),(5305678314021330,7074237752028440),(-18357953355256130,-17678029156913310),(-12916323731298583,-11839963420357035),(-16318180760227671,-14958332363542032),(-15069044353181680,-13891974187084901),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((256,9128,0,0),[(63668139768255964,66026219018932111),(155633230544625685,156517510263629240),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-11839963420357035),(-14958332363542032,-13598483966856393),(-16135959354696737,-15069044353181680),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((256,9128,2,0),[(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-11839963420357035),(-13598483966856393,-10878787173485114),(-16814008344226712,-15069044353181680),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((256,9137,0,0),[(63668139768255964,66026219018932111),(155633230544625685,156517510263629240),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-11839963420357035,-10763603109415486),(-17678029156913310,-16318180760227671),(-15069044353181680,-14070232424943749),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L9066S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9066S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9066S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L9066S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9066S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9066S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L9066S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9066S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9066S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L9066S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9066S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9066S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L9104S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9104S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9104S0O0.localLedger at h
  simp at h
theorem linksP256L9104S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9104S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9104S1O0.localLedger at h
  simp at h
theorem linksP256L9123S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9123S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9123S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L9123S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9123S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9123S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L9123S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9123S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9123S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L9123S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9123S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9123S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L9123S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9123S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9123S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L9126S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9126S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9126S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L9126S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9126S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9126S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L9128S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9128S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9128S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L9128S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9128S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9128S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L9137S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9137S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9137S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0024
