import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0003
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,4724,0,0),[(61310060517579817,63668139768255964),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10225422953944712,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-11439343373632485),(-4079545190056918,-2719696793371279),(-1076360310941549,-807270233206162)]),((256,4724,1,0),[(61310060517579817,63668139768255964),(148558992792597245,152096111668611465),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10225422953944712,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-11134812128557513),(-4079545190056918,-2719696793371279),(-1076360310941549,-807270233206162)]),((256,4899,0,0),[(61310060517579817,63668139768255964),(152096111668611465,155633230544625685),(7074237752028440,8842797190035550),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-14867841536229276,-12916323731298583),(-4419507289228328,-4079545190056918),(-3229080932824647,-2152720621883098)]),((256,4899,2,0),[(61310060517579817,63668139768255964),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10374516601192648,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-11580685785489761),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((256,4923,0,0),[(64847179393594037,66026219018932111),(148558992792597245,155633230544625685),(10611356628042660,12379916066049770),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-15943622504114759,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,4923,1,0),[(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8783594452378136),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,4923,2,0),[(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9521706328842485),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,4923,3,0),[(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-16240602113334556,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,4923,4,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-15343312129336663,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,4923,6,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10671687883612586,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-10124782274079758),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,5026,0,0),[(63668139768255964,66026219018932111),(141484755040568805,148558992792597245),(3537118876014220,7074237752028440),(-22437498545313047,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-9436981009772690),(-2719696793371279,-2039772595028460),(-2152720621883098,0)]),((256,5026,1,0),[(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9397859500817618),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((256,5026,2,0),[(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-16291051796648331,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((256,5026,3,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-15439645206230028,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L4724S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4724S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4724S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L4724S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4724S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4724S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L4899S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4899S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4899S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L4899S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4899S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4899S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L4923S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4923S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4923S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L4923S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4923S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4923S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L4923S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4923S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4923S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L4923S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4923S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4923S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L4923S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4923S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4923S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L4923S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4923S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4923S5O0.localLedger at h
  simp at h
theorem linksP256L4923S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4923S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4923S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L4923S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4923S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4923S7O0.localLedger at h
  simp at h
theorem linksP256L5026S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5026S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5026S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L5026S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5026S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5026S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L5026S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5026S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5026S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L5026S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L5026S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L5026S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0003
