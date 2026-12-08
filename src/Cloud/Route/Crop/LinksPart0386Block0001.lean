import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0386Block0001
import Cloud.Route.Crop.Target0386
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0386Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((386,979,2,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8346936241147399,-6458161865649292),(-21757574346970227,-16318180760227671),(-11934118196182633,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((386,979,3,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8370224534964517,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((386,979,4,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8370224534964517,-6458161865649292),(-16318180760227671,-10878787173485114),(-12010002048463975,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((386,979,5,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8414768377870943,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((386,979,6,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8430376052739558,-6458161865649292),(-16318180760227671,-10878787173485114),(-12010002048463975,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((386,979,14,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6989322890884831,-6458161865649292),(-21757574346970227,-16318180760227671),(-9691780985746446,-8610882487532389),(-10348511015504360,-5439393586742557),(0,2152720621883097)]),((386,979,20,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12759358512477943,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]),((386,979,21,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(-16318180760227671,-13306583337152357),(-8117064589831065,-6458161865649292),(-19989753687096364,-16318180760227671),(-12916323731298583,-9496735490204582),(-5439393586742557,0),(0,1528695372331178)]),((386,979,22,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8910651446217393),(-5439393586742557,0),(0,2152720621883097)]),((386,992,0,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6996342021120067,-6458161865649292),(-10878787173485114,-5806977388328536),(-11087881738136552,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]),((386,992,1,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-7534522176590841,-6996342021120067),(-10878787173485114,-5897303744182900),(-11317741860237840,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]),((386,992,2,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-8072702332061615,-7534522176590841),(-10878787173485114,-6302637798709410),(-11501807940176144,-8746620259725394),(-5439393586742557,0),(0,2064541582331064)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0386.rows batchQueries = true := by native_decide
theorem linksP386L979S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L979S2O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L979S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP386L979S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L979S3O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L979S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP386L979S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L979S4O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L979S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP386L979S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L979S5O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L979S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP386L979S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L979S6O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L979S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP386L979S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L979S11O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L979S11O0.localLedger at h
  simp at h
theorem linksP386L979S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L979S14O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L979S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP386L979S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L979S15O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L979S15O0.localLedger at h
  simp at h
theorem linksP386L979S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L979S16O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L979S16O0.localLedger at h
  simp at h
theorem linksP386L979S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L979S17O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L979S17O0.localLedger at h
  simp at h
theorem linksP386L979S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L979S20O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L979S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP386L979S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L979S21O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L979S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP386L979S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L979S22O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L979S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP386L992S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L992S0O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L992S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP386L992S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L992S1O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L992S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP386L992S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L992S2O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L992S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0386Block0001
