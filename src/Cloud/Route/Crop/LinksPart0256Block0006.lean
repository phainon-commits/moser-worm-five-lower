import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0006
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,5635,4,0),[(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-16318180760227671,-13598483966856393),(-16207028318544465,-15069044353181680),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((256,5635,5,0),[(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12704971602225937,-11839963420357035),(-16318180760227671,-13598483966856393),(-15069044353181680,-13393372385715399),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((256,5645,2,0),[(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17219659452166989,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]),((256,5645,5,0),[(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17122896912013157,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]),((256,5725,2,0),[(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(6189958033024885,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16385533713950862,-15069044353181680),(-5439393586742557,-4079545190056918),(-3767261088295421,-3229080932824647)]),((256,5747,0,0),[(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(6189958033024885,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16859194220296016,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]),((256,5747,1,0),[(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17122865927247721,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]),((256,5756,0,0),[(63668139768255964,66026219018932111),(155633230544625685,156517510263629240),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-11839963420357035,-10763603109415486),(-17678029156913310,-16318180760227671),(-16570179136945231,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]),((256,5756,1,0),[(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-13422192541026809),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]),((256,5756,4,0),[(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-16644219755971083,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]),((256,5762,0,0),[(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(6189958033024885,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-11839963420357035),(-14958332363542032,-13598483966856393),(-16531446018422024,-15069044353181680),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]),((256,5762,1,0),[(63668139768255964,66026219018932111),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-11839963420357035),(-16318180760227671,-13598483966856393),(-16676820052665722,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]),((256,5762,2,0),[(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-11839963420357035),(-13598483966856393,-10878787173485114),(-16966939778933108,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]),((256,5762,3,0),[(63668139768255964,66026219018932111),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-11839963420357035),(-13598483966856393,-10878787173485114),(-16511526417126179,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L5635S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5635S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5635S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L5635S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5635S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5635S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L5645S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5645S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5645S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L5645S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5645S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5645S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L5725S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5725S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5725S0O0.localLedger at h
  simp at h
theorem linksP256L5725S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5725S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5725S1O0.localLedger at h
  simp at h
theorem linksP256L5725S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5725S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5725S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L5747S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5747S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5747S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L5747S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5747S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5747S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L5756S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5756S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5756S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L5756S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5756S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5756S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L5756S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5756S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5756S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L5762S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5762S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5762S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L5762S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5762S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5762S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L5762S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5762S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5762S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L5762S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5762S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5762S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0006
