import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0011
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0011
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,6459,4,0),[(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-14282323144355285,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((256,6459,6,0),[(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-14223543603170726,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((256,6459,7,0),[(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(3537118876014220,5305678314021330),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-14151073119118961,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((256,6505,0,0),[(58951981266903670,61310060517579817),(152096111668611465,155633230544625685),(3094979016512442,3537118876014220),(-20397725950284588,-19037877553598949),(-10225422953944712,-9687242798473938),(-16318180760227671,-14958332363542032),(-12916323731298583,-11601324521574105),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((256,6505,1,0),[(58951981266903670,61310060517579817),(152096111668611465,155633230544625685),(1768559438007110,3537118876014220),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11297653644171946),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((256,6541,0,0),[(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-15550997247448719,-13598483966856393),(-10225422953944712,-9687242798473938),(-10878787173485114,-8926347751926675),(-13987168753992469,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6541,1,0),[(57772941641565597,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-10225422953944712),(-10878787173485114,-8159090380113836),(-14544792210062497,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6541,2,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-16770193724171950,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6541,3,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-9030269214048175),(-10878787173485114,-7256384907636020),(-14959495192965818,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6541,4,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-9599167521857317),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6541,5,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-9320239060519962),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6576,0,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-11838942364249517,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6576,1,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-7534522176590841,-6996342021120067),(-19037877553598949,-16318180760227671),(-12247778417846270,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6576,2,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-12596382249162660,-8894902538464463),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6576,3,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-12916323731298583,-9232908138849755),(-5439393586742557,-2719696793371279),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L6459S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6459S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6459S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L6459S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6459S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6459S5O0.localLedger at h
  simp at h
theorem linksP256L6459S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6459S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6459S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L6459S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6459S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6459S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L6505S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6505S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6505S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L6505S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6505S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6505S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L6541S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6541S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6541S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L6541S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6541S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6541S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L6541S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6541S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6541S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L6541S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6541S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6541S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L6541S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6541S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6541S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L6541S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6541S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6541S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L6576S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6576S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6576S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L6576S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6576S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6576S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L6576S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6576S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6576S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP256L6576S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6576S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6576S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0011
