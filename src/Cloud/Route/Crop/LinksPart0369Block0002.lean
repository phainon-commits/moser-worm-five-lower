import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0002
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,506,1,0),[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-6458161865649292,-4560330571156556),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1614540466412324,-1076360310941549)]),((369,506,2,0),[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-6458161865649292,-4380401317691969),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]),((369,506,3,0),[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-6458161865649292,-4623788811921998),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1614540466412324,-1076360310941549)]),((369,506,4,0),[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-6458161865649292,-4445243064262939),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]),((369,506,5,0),[(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8539146990939810,-6458161865649292),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]),((369,506,11,0),[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4687247052687439),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1614540466412324,-1076360310941549)]),((369,506,12,0),[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4510084810833909),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]),((369,506,13,0),[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4574926557404879),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]),((369,507,3,0),[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8027330547399693,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1614540466412324,-1076360310941549)]),((369,507,4,0),[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8197371337234455,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]),((369,507,7,0),[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4687247052687439),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1614540466412324,-1076360310941549)]),((369,507,8,0),[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-4510084810833909),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]),((369,507,9,0),[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4574926557404879),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]),((369,526,0,0),[(58362461454234633,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-9717360711053970,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((369,526,1,0),[(58362461454234633,58951981266903670),(208690013684838987,212227132560853208),(0,3537118876014220),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-9717360711053970,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((369,526,2,0),[(56593902016227524,58951981266903670),(208690013684838987,212227132560853208),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10700749431864023,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L506S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L506S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L506S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L506S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L506S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L506S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L506S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L506S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L506S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L506S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L506S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L506S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L506S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L506S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L506S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L506S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L506S11O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L506S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L506S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L506S12O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L506S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L506S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L506S13O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L506S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L507S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L507S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L507S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L507S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L507S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L507S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L507S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L507S7O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L507S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L507S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L507S8O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L507S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L507S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L507S9O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L507S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L526S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L526S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L526S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L526S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L526S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L526S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L526S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L526S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L526S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0002
