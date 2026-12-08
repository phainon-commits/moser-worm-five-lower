import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0386Block0005
import Cloud.Route.Crop.Target0386
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0386Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((386,1393,10,0),[(66026219018932111,75458536021636699),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-3162686345102158),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((386,1603,0,0),[(66026219018932111,70742377520284405),(141484755040568805,148558992792597245),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(-4305441243766195,-3767261088295421),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2078380243266048)]),((386,1951,0,0),[(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-5911450091044427,0),(-10878787173485114,-8159090380113836),(4305441243766194,5381801554707742)]),((386,1951,1,0),[(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-6774575407981118,0),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291)]),((386,1951,2,0),[(56593902016227524,75458536021636699),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8519822585370719,-1189670877566),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291)]),((386,1951,3,0),[(56593902016227524,75458536021636699),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-20639582761073266,-10878787173485114),(-7508766630753864,-1339793507256988),(-10878787173485114,-8159090380113836),(4305441243766194,6433621210847795)]),((386,1951,4,0),[(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(-1437494237285194,0),(-20227986901624860,-10878787173485114),(-6061066876425078,0),(-10878787173485114,-8159090380113836),(4305441243766194,6419944679499396)]),((386,1964,0,0),[(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4934710845012194,0),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]),((386,1964,1,0),[(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-20319213256828757,-10878787173485114),(-5746866943382098,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]),((386,1964,2,0),[(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2144658097686194,0),(-21757574346970227,-10878787173485114),(-7706886103257385,-666777020094621),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]),((386,1964,3,0),[(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-16318180760227671,-11010438559520228),(-1415755181739892,0),(-16416950104375458,-10878787173485114),(-6304784394435801,-2730527410043149),(-8159090380113836,-5439393586742557),(4305441243766194,5477891076933261)]),((386,1964,4,0),[(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2144658097686194,0),(-21757574346970227,-10878787173485114),(-7278791216502115,-2034136159950819),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]),((386,1964,5,0),[(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(212227132560853208,219301370312881648),(-16318180760227671,-12618020424076308),(-1338284621237834,0),(-14576219409126199,-10878787173485114),(-7291648453006302,-4905750177392410),(-8159090380113836,-5439393586742557),(4305441243766194,5049223332305389)]),((386,1978,0,0),[(66026219018932111,75458536021636699),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-5875685745395582,0),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]),((386,1978,1,0),[(66026219018932111,75458536021636699),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8146353119503721,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0386.rows batchQueries = true := by native_decide
theorem linksP386L1393S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1393S10O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1393S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP386L1603S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1603S0O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1603S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP386L1951S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1951S0O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1951S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP386L1951S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1951S1O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1951S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP386L1951S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1951S2O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1951S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP386L1951S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1951S3O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1951S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP386L1951S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1951S4O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1951S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP386L1951S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1951S5O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1951S5O0.localLedger at h
  simp at h
theorem linksP386L1964S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1964S0O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1964S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP386L1964S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1964S1O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1964S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP386L1964S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1964S2O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1964S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP386L1964S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1964S3O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1964S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP386L1964S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1964S4O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1964S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP386L1964S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1964S5O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1964S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP386L1978S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1978S0O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1978S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP386L1978S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P386L1978S1O0.localLedger k = some b → Target0386.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P386L1978S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0386Block0005
