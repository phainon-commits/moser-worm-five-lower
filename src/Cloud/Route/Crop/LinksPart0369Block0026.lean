import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0026
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0026
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,3629,0,0),[(63668139768255964,64847179393594037),(210458573122846097,211342852841849652),(7074237752028440,7516377611530217),(17678029156913308,17848010206499012),(-6823388663334291,-6458161865649292),(8499052479285243,8839014578456653),(-8610882487532389,-8141727021966485),(3739583090885507,4079545190056917),(-1883630544147711,-1614540466412324)]),((369,3629,1,0),[(63668139768255964,64847179393594037),(210458573122846097,211342852841849652),(7074237752028440,7516377611530217),(17678029156913308,17848010206499012),(-6817686745918070,-6458161865649292),(8159090380113834,8499052479285243),(-8610882487532389,-8147580980906126),(3739583090885507,4079545190056917),(-1883630544147711,-1614540466412324)]),((369,3630,0,0),[(63668139768255964,64847179393594037),(211342852841849652,212227132560853208),(7074237752028440,7516377611530217),(17678029156913308,17848010206499012),(-6909086039347658,-6458161865649292),(8499052479285243,8839014578456653),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-1883630544147711,-1614540466412324)]),((369,3630,1,0),[(63668139768255964,64847179393594037),(211342852841849652,212227132560853208),(7074237752028440,7516377611530217),(17678029156913308,17848010206499012),(-6903506619841302,-6458161865649292),(8159090380113834,8499052479285243),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-1883630544147711,-1614540466412324)]),((369,3653,2,0),[(62489100142917890,63668139768255964),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6669328806705261,-6458161865649292),(8159090380113834,8839014578456653),(-8610882487532389,-8084555085704912),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]),((369,3653,3,0),[(62489100142917890,63668139768255964),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6684202935266570,-6458161865649292),(8839014578456653,9518938776799473),(-8610882487532389,-8069705456725576),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]),((369,3653,4,0),[(62489100142917890,63668139768255964),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6835429487298029,-6458161865649292),(8159090380113834,8839014578456653),(-8610882487532389,-7909440720673940),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]),((369,3653,5,0),[(62489100142917890,63668139768255964),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6848840846700368,-6458161865649292),(8839014578456653,9518938776799473),(-8610882487532389,-7968689356795686),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]),((369,3668,1,0),[(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8175375036078437,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,3668,5,0),[(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8139793716718449,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,3668,7,0),[(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-7573818785499424,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6558420640265843),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,3676,4,0),[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6819083222090524),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,3676,5,0),[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-6813546316564649),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,3677,1,0),[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-4580903014254385),(8159090380113834,9518938776799473),(-10477861602561844,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,3677,2,0),[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4491762005821945),(8159090380113834,9518938776799473),(-10495723238971966,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,3677,3,0),[(66026219018932111,70742377520284405),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9325900625683522),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L3629S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3629S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3629S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L3629S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3629S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3629S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L3630S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3630S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3630S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L3630S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3630S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3630S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L3653S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3653S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3653S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L3653S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3653S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3653S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L3653S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3653S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3653S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L3653S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3653S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3653S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L3668S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3668S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3668S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L3668S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3668S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3668S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L3668S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3668S7O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3668S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L3676S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3676S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3676S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L3676S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3676S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3676S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L3677S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3677S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3677S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L3677S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3677S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3677S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L3677S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3677S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3677S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0026
