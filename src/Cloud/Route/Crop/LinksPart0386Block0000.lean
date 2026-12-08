import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0386Block0000
import Cloud.Route.Crop.Target0386
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0386Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((386,431,0,0),[(16506554754733027,17685594380071100),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1614540466412324),(-24477271140341506,-21757574346970227),(-1447427376623322,0),(-5439393586742557,0),(1432657010997427,4305441243766194)]),((386,431,1,0),[(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-27196967933712784,-21757574346970227),(-1997334184947829,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((386,431,2,0),[(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-27196967933712784,-21757574346970227),(-2020438731900150,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((386,724,0,0),[(56593902016227524,61310060517579817),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(-5381801554707744,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-7223067637880703),(-5439393586742557,-4079545190056918),(2152720621883097,2690900777353871)]),((386,967,0,0),[(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(221069929750888758,222838489188895868),(-21757574346970227,-10878787173485114),(-7425555241734805,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,1076360310941548)]),((386,967,1,0),[(56593902016227524,75458536021636699),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,-651650689954180),(-10878787173485114,0),(0,2152720621883097)]),((386,967,3,0),[(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-16734099354742412,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]),((386,967,4,0),[(56593902016227524,75458536021636699),(155633230544625685,169781706048682566),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-15178027140708404,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]),((386,967,5,0),[(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,-2287283134717344),(-10878787173485114,0),(0,2152720621883097)]),((386,967,6,0),[(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-15585750625053211,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]),((386,967,7,0),[(56593902016227524,75458536021636699),(155633230544625685,169781706048682566),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-14698993299575842,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]),((386,967,9,0),[(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-10878787173485114,0),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-15708260064132735,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]),((386,967,10,0),[(56593902016227524,75458536021636699),(155633230544625685,169781706048682566),(219301370312881648,222838489188895868),(-10878787173485114,0),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-16356789219113192,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]),((386,979,0,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-17151642848002707),(-6996342021120067,-6458161865649292),(-20895178252885200,-16318180760227671),(-12083761642873079,-8610882487532389),(-8159090380113836,-5439393586742557),(0,1874377988785270)]),((386,979,1,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-17111991715731456),(-7534522176590841,-6996342021120067),(-20907824360638856,-16318180760227671),(-12402955887758829,-8610882487532389),(-8159090380113836,-5439393586742557),(0,1437608088283774)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0386.rows batchQueries = true := by native_decide
theorem linksP386L431S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L431S0O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L431S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP386L431S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L431S1O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L431S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP386L431S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L431S2O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L431S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP386L724S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L724S0O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L724S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP386L967S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L967S0O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L967S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP386L967S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L967S1O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L967S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP386L967S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L967S3O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L967S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP386L967S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L967S4O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L967S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP386L967S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L967S5O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L967S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP386L967S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L967S6O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L967S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP386L967S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L967S7O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L967S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP386L967S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L967S8O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L967S8O0.localLedger at h
  simp at h
theorem linksP386L967S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L967S9O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L967S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP386L967S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L967S10O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L967S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP386L979S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L979S0O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L979S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP386L979S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L979S1O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L979S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0386Block0000
