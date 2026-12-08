import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0002
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,4671,0,0),[(58362461454234633,58951981266903670),(152096111668611465,155633230544625685),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-14282076707383675,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,4671,3,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9464139516965586,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-9094092786815388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,4677,1,0),[(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10149886419266633,-9226518071410471),(-20397725950284588,-19037877553598949),(-13123345919545490,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((256,4677,2,0),[(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8795375869003337),(-19037877553598949,-17678029156913310),(-14379378238340910,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((256,4677,3,0),[(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8795375869003337),(-19037877553598949,-17678029156913310),(-14379378238340910,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((256,4677,4,0),[(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9265203631921614),(-17678029156913310,-16318180760227671),(-14486402500461683,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((256,4677,5,0),[(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9265202911345673),(-17678029156913310,-16318180760227671),(-14486402500461683,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((256,4677,6,0),[(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10401597286183982,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((256,4677,7,0),[(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10401597286183982,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((256,4684,0,0),[(61310060517579817,66026219018932111),(152096111668611465,155633230544625685),(2652839157010665,3537118876014220),(-23117422743655867,-21757574346970227),(-10225422953944712,-9687242798473938),(-19037877553598949,-16318180760227671),(-14401325540332982,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((256,4684,2,0),[(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10727839484342582,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((256,4684,3,0),[(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-14904644952384148,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,-465087093806521)]),((256,4684,4,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-14051408819653222,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((256,4684,5,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10182516259574827,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-11276603459225646),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((256,4684,6,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-14065083189273799,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,-1017043220105466)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L4671S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4671S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4671S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L4671S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4671S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4671S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L4677S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4677S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4677S0O0.localLedger at h
  simp at h
theorem linksP256L4677S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4677S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4677S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L4677S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4677S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4677S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L4677S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4677S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4677S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L4677S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4677S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4677S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L4677S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4677S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4677S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L4677S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4677S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4677S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L4677S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4677S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4677S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L4684S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4684S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4684S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L4684S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4684S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4684S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L4684S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4684S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4684S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L4684S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4684S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4684S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L4684S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4684S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4684S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP256L4684S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L4684S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L4684S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0002
