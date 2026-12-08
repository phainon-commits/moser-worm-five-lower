import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0832Block0005
import Cloud.Route.Crop.Target0832
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0832Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((832,4313,0,0),[(68384298269608258,68973818082277294),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-7532900880724987,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-7265432098855454),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((832,4313,1,0),[(68384298269608258,68973818082277294),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,1359848396685639),(-7375099793813507,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-7265432098855454),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((832,4313,8,0),[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-7269095867224312,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((832,4316,0,0),[(69563337894946331,70152857707615368),(339563412097365133,341331971535372243),(3537118876014220,5305678314021330),(0,679924198342819),(-7374360482898678,-6458161865649292),(-3739583090885509,-3399620991714099),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((832,4320,1,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-8448267953339176,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((832,4320,3,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-8566427996042570,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]),((832,4333,1,0),[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-8606451666074997,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((832,4337,26,0),[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(0,1359848396685639),(-8040233900764065,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-6846065908753966),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((832,4416,0,0),[(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(5305678314021330,7074237752028440),(3399620991714097,3569602041299802),(-7440279490500515,-6458161865649292),(-1444838921478493,-1359848396685640),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]),((832,4416,2,0),[(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(0,3537118876014220),(3399620991714097,3739583090885507),(-7358342079744047,-6458161865649292),(-1699810495857050,-1359848396685640),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((832,4417,5,0),[(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(0,3537118876014220),(3399620991714097,3739583090885507),(-7383996024373430,-6458161865649292),(-1699810495857050,-1359848396685640),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((832,4417,6,0),[(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(0,3537118876014220),(3399620991714097,3739583090885507),(-7528439074502158,-6458161865649292),(-1699810495857050,-1359848396685640),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((832,4417,7,0),[(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(0,3537118876014220),(3399620991714097,3739583090885507),(-7080908813482978,-6458161865649292),(-1699810495857050,-1359848396685640),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]),((832,4477,33,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(0,2719696793371278),(-8593411403281953,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((832,4477,35,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(0,2719696793371278),(-8588405562224138,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((832,4477,37,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(0,2719696793371278),(-7927689306364046,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0832.rows batchQueries = true := by native_decide
theorem linksP832L4313S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4313S0O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4313S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP832L4313S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4313S1O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4313S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP832L4313S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4313S8O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4313S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP832L4316S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4316S0O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4316S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP832L4320S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4320S1O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4320S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP832L4320S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4320S3O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4320S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP832L4333S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4333S1O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4333S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP832L4337S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4337S26O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4337S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP832L4416S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4416S0O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4416S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP832L4416S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4416S2O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4416S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP832L4417S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4417S5O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4417S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP832L4417S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4417S6O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4417S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP832L4417S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4417S7O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4417S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP832L4477S33O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4477S33O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4477S33O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP832L4477S35O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4477S35O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4477S35O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP832L4477S37O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4477S37O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4477S37O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0832Block0005
