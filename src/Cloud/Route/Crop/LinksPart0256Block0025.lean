import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0025
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0025
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,9137,1,0),[(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-16721583671233964,-15069044353181680),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((256,9137,3,0),[(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-16644219755971083,-15069044353181680),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((256,9204,0,0),[(64847179393594037,66026219018932111),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12867011116818727,-10763603109415486),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-1359848396685640,-1019886297514230),(-3229080932824647,-2152720621883098)]),((256,9204,2,0),[(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16536988688555421,-15069044353181680),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]),((256,9204,3,0),[(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12641175411344457,-10763603109415486),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]),((256,9211,0,0),[(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(6189958033024885,7074237752028440),(-17678029156913310,-16318180760227671),(-12826098976651813,-11839963420357035),(-12238635570170754,-10878787173485114),(-16051221785835955,-15069044353181680),(-1359848396685640,-679924198342820),(-3767261088295421,-3229080932824647)]),((256,9536,1,0),[(61310060517579817,66026219018932111),(159170349420639905,162707468296654125),(6632097892526662,7074237752028440),(-12238635570170754,-10878787173485114),(-13185413809033971,-12916323731298583),(-10878787173485114,-9518938776799475),(-16868083965672475,-15069044353181680),(-1359848396685640,-679924198342820),(-4066967356873613,-2152720621883098)]),((256,9536,2,0),[(61310060517579817,66026219018932111),(155633230544625685,159170349420639905),(6189958033024885,7074237752028440),(-12238635570170754,-10878787173485114),(-13454503886769358,-12916323731298583),(-10878787173485114,-8159090380113836),(-16954738266534666,-15069044353181680),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((256,10227,0,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11301783264886261,-10763603109415486),(-19037877553598949,-16318180760227671),(-16368289611121645,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10227,1,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11839963420357035,-11301783264886261),(-19037877553598949,-16318180760227671),(-16785960646323389,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10227,2,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-17127414923159336,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-79171840297292)]),((256,10227,3,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21526569950275616,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((256,10227,4,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-9967525942579205),(-2719696793371279,0),(-2152720621883098,0)]),((256,10227,5,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12297311528563882,-10763603109415486),(-19867518066874185,-16318180760227671),(-12916323731298583,-11338898690423315),(-2719696793371279,0),(-2152720621883098,-69344625622399)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L9137S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9137S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9137S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L9137S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9137S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9137S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L9204S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9204S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9204S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L9204S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9204S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9204S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L9204S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9204S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9204S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L9211S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9211S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9211S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L9211S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9211S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9211S1O0.localLedger at h
  simp at h
theorem linksP256L9536S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9536S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9536S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L9536S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9536S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9536S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L9955S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9955S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9955S0O0.localLedger at h
  simp at h
theorem linksP256L10227S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L10227S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L10227S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L10227S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L10227S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L10227S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L10227S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L10227S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0025
