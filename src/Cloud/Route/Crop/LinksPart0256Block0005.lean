import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0005
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,5473,0,0),[(63668139768255964,66026219018932111),(162707468296654125,169781706048682566),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12051795453005974,-8610882487532389),(-19037877553598949,-16318180760227671),(-14875527199209361,-12916323731298583),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]),((256,5473,1,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-16853706313934087,-12916323731298583),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]),((256,5586,0,0),[(63078619955586927,63668139768255964),(155633230544625685,157401789982632795),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-12378143575827809,-11839963420357035),(-17678029156913310,-16318180760227671),(-15965133137086962,-15069044353181680),(-4249526239642623,-4079545190056918),(-3229080932824647,-2152720621883098)]),((256,5586,3,0),[(62489100142917890,63668139768255964),(155633230544625685,159170349420639905),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-12378143575827809,-11839963420357035),(-19037877553598949,-17678029156913310),(-15069044353181680,-14191622809587863),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]),((256,5613,3,0),[(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16907821567056571,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,5613,5,0),[(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16915211073325161,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,5614,0,0),[(63668139768255964,66026219018932111),(152096111668611465,155633230544625685),(6189958033024885,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17124828776109314,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]),((256,5614,2,0),[(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17219674584261737,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]),((256,5635,0,0),[(62489100142917890,63668139768255964),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12902431747744011,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-13901526141750569),(-4419507289228328,-4079545190056918),(-3229080932824647,-2152720621883098)]),((256,5635,1,0),[(62489100142917890,63668139768255964),(148558992792597245,152096111668611465),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-18981726313156923,-16318180760227671),(-15069044353181680,-13836816981152629),(-4419507289228328,-4079545190056918),(-3229080932824647,-2177718842406735)]),((256,5635,2,0),[(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-16347740947029850,-15069044353181680),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((256,5635,3,0),[(61310060517579817,63668139768255964),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12729723385777965,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-13367515238670829),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L5465S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5465S14O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5465S14O0.localLedger at h
  simp at h
theorem linksP256L5473S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5473S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5473S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L5473S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5473S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5473S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L5473S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5473S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5473S2O0.localLedger at h
  simp at h
theorem linksP256L5586S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5586S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5586S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L5586S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5586S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5586S1O0.localLedger at h
  simp at h
theorem linksP256L5586S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5586S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5586S2O0.localLedger at h
  simp at h
theorem linksP256L5586S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5586S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5586S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L5613S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5613S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5613S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L5613S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5613S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5613S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L5614S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5614S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5614S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L5614S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5614S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5614S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L5635S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5635S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5635S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L5635S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5635S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5635S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L5635S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5635S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5635S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L5635S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5635S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5635S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0005
