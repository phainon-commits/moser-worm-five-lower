import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0131Block0007
import Cloud.Route.Crop.Target0131
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0131Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((131,2333,2,0),[(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-11255582097316962,-8610882487532389),(-5439393586742557,-2719696793371279),(0,1307992329280230)]),((131,2333,3,0),[(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-6996342021120067,-6458161865649292),(-21757574346970227,-19037877553598949),(-11297637791501258,-8610882487532389),(-5439393586742557,-2719696793371279),(0,1461204788603374)]),((131,2333,4,0),[(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-19080929444020818),(-7534522176590841,-6996342021120067),(-21724332017112710,-19037877553598949),(-11222070272057743,-8610882487532389),(-5439393586742557,-2719696793371279),(0,1012224008216211)]),((131,2333,5,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12504446126657489,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2127829046598636)]),((131,2333,6,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12249522932197929,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((131,2333,7,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-21558172969868771,-16318180760227671),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-10885435927686993,-8610882487532389),(-5439393586742557,-2719696793371279),(0,1930026627508881)]),((131,2333,10,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12001945288874595,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((131,2338,2,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((131,2385,0,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-11254999871957135,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((131,2385,1,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-7534522176590841,-6996342021120067),(-19037877553598949,-16318180760227671),(-11494494094381295,-8610882487532389),(-5439393586742557,-2719696793371279),(0,1817077790006310)]),((131,2385,2,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-11453840640976977,-8721602583651366),(-5439393586742557,-2719696793371279),(0,1307992329280230)]),((131,2385,3,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-6996342021120067,-6458161865649292),(-21757574346970227,-19037877553598949),(-11568330790416019,-8610882487532389),(-5439393586742557,-2719696793371279),(0,1990276143611814)]),((131,2385,4,0),[(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-7534522176590841,-6996342021120067),(-21757574346970227,-19037877553598949),(-11839294725884363,-8610882487532389),(-5439393586742557,-2719696793371279),(0,1556335944828187)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0131.rows batchQueries = true := by native_decide
theorem linksP131L2333S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2333S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2333S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP131L2333S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2333S3O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2333S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP131L2333S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2333S4O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2333S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP131L2333S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2333S5O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2333S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP131L2333S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2333S6O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2333S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP131L2333S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2333S7O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2333S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP131L2333S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2333S8O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2333S8O0.localLedger at h
  simp at h
theorem linksP131L2333S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2333S10O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2333S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP131L2338S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2338S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2338S0O0.localLedger at h
  simp at h
theorem linksP131L2338S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2338S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2338S1O0.localLedger at h
  simp at h
theorem linksP131L2338S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2338S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2338S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP131L2385S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S0O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP131L2385S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S1O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP131L2385S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S2O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP131L2385S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S3O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP131L2385S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P131L2385S4O0.localLedger k = some b → Target0131.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P131L2385S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0131Block0007
