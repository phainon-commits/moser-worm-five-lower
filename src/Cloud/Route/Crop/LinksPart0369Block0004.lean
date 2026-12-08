import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0004
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,689,0,0),[(61310060517579817,62489100142917890),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16658142859399078),(-6996342021120067,-6458161865649292),(6119317785085375,6799241983428195),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-3040951525158543,-2152720621883098)]),((369,704,6,0),[(58951981266903670,61310060517579817),(208690013684838987,210458573122846097),(0,3537118876014220),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7704020372742496),(0,1359848396685639),(-2152720621883098,-303998018879091)]),((369,714,0,0),[(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(5305678314021330,7074237752028440),(13767714469046197,14958332363542030),(-6861796982252374,-6727251943384680),(5439393586742556,6630363662729251),(-8072702332061615,-7938157293193922),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((369,714,1,0),[(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(3537118876014220,5305678314021330),(14015345434989119,14958332363542030),(-6861796982252374,-6727251943384680),(5439393586742556,6384131334686605),(-8072702332061615,-7938157293193922),(1359848396685639,2719696793371278),(-2152720621883098,-1435458610253622)]),((369,719,6,0),[(60131020892241743,60720540704910780),(208690013684838987,209132153544340764),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6727251943384680,-6458161865649292),(6799241983428195,7906969865774380),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1349720161411653)]),((369,722,4,0),[(60720540704910780,61310060517579817),(208690013684838987,209132153544340764),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6727251943384680,-6458161865649292),(6799241983428195,7479166181771014),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1328360128810990)]),((369,724,3,0),[(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6727251943384680,-6458161865649292),(6799241983428195,8134914697026140),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1185676725128667)]),((369,725,0,0),[(60131020892241743,61310060517579817),(209132153544340764,209574293403842542),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6592706904516986,-6458161865649292),(5439393586742556,6379620529299831),(-7803612254326228,-7669067215458535),(1359848396685639,2719696793371278),(-2152720621883098,-1444851317636465)]),((369,725,1,0),[(60131020892241743,61310060517579817),(208690013684838987,209132153544340764),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6592706904516986,-6458161865649292),(5439393586742556,6351103015883381),(-7803612254326228,-7669067215458535),(1359848396685639,2719696793371278),(-2152720621883098,-1468451620835768)]),((369,725,4,0),[(60131020892241743,61310060517579817),(208690013684838987,209574293403842542),(3537118876014220,5305678314021330),(15252838055414520,16318180760227669),(-6727251943384680,-6458161865649292),(6799241983428195,7869061086126967),(-7803612254326228,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1380410211288346)]),((369,767,4,0),[(61310060517579817,62489100142917890),(209574293403842542,210016433263344319),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-7265432098855454,-6996342021120067),(6799241983428195,8079429629040996),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1203410819597342)]),((369,769,0,0),[(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(3537118876014220,5305678314021330),(15978218661056259,16318180760227669),(-7130887059987761,-6996342021120067),(6119317785085375,6799241983428195),(-8610882487532389,-8476337448664696),(1359848396685639,2719696793371278),(-2152720621883098,-1197830679515045)]),((369,769,1,0),[(61310060517579817,62489100142917890),(210016433263344319,210458573122846097),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-7265432098855454,-6996342021120067),(6799241983428195,8105135455138086),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1181997464377091)]),((369,785,6,0),[(62489100142917890,63668139768255964),(210016433263344319,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-7265432098855454,-6996342021120067),(6799241983428195,7550914558658529),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1576278604554123)]),((369,790,0,0),[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6932744709198131,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-8476337448664696),(0,1359848396685639),(-3043126943922548,-2152720621883098)]),((369,790,7,0),[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(0,3537118876014220),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7697363692205272),(0,1359848396685639),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L689S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L689S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L689S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L704S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L704S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L704S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L714S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L714S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L714S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L714S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L714S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L714S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L719S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L719S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L719S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L722S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L722S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L722S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L724S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L724S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L724S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L725S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L725S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L725S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L725S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L725S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L725S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L725S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L725S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L725S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L767S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L767S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L767S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L769S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L769S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L769S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L769S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L769S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L769S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L785S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L785S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L785S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L790S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L790S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L790S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L790S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L790S7O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L790S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0004
