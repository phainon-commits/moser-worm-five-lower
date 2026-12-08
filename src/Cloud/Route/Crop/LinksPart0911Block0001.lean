import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0911Block0001
import Cloud.Route.Crop.Target0911
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0911Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((911,1704,5,0),[(0,4716158501352293),(438602740625763297,445676978377791737),(219301370312881648,222838489188895868),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,12315947784109912),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((911,1734,0,0),[(0,4716158501352293),(438602740625763297,445676978377791737),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(8610882487532388,11823530686036685),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]),((911,2417,0,0),[(0,4716158501352293),(431528502873734856,438602740625763297),(223722768907899423,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11301783264886259),(-16318180760227671,-13598483966856393),(12916323731298582,16098065707144072),(-2719696793371279,0),(3767261088295419,4305441243766194)]),((911,2417,2,0),[(0,4716158501352293),(431528502873734856,438602740625763297),(222838489188895868,224607048626902978),(-21406657466885220,-16318180760227671),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12916323731298582,15739365165751087),(-5439393586742557,0),(3229080932824645,4305441243766194)]),((911,2417,3,0),[(0,4716158501352293),(431528502873734856,438602740625763297),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13919310676535071,-10878787173485114),(12916323731298582,15275338759728804),(-4907915508093251,0),(3229080932824645,4305441243766194)]),((911,2417,4,0),[(0,4716158501352293),(438602740625763297,445676978377791737),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(9181634837236127,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]),((911,2417,5,0),[(0,4716158501352293),(445676978377791737,452751216129820178),(222838489188895868,224607048626902978),(-21757574346970227,-16569450634669507),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(9294105212314286,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]),((911,2417,7,0),[(0,4716158501352293),(445676978377791737,452751216129820178),(222838489188895868,224607048626902978),(-16318180760227671,-14664458256481283),(10763603109415485,11588545827847419),(-12603371115208399,-10878787173485114),(10911256325358603,12257025568889158),(-3747339325271754,0),(3402094098413472,4305441243766194)]),((911,2429,0,0),[(0,4716158501352293),(431528502873734856,438602740625763297),(223722768907899423,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-10878787173485114,-8159090380113836),(12916323731298582,14818051900476889),(-4967664223917620,0),(3767261088295419,4305441243766194)]),((911,2429,1,0),[(0,4716158501352293),(431528502873734856,438602740625763297),(222838489188895868,224607048626902978),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-5439393586742557),(12916323731298582,15482831484064779),(-5091769018129143,0),(3229080932824645,4305441243766194)]),((911,2535,0,0),[(0,1179039625338073),(431528502873734856,438602740625763297),(221069929750888758,222838489188895868),(-21757574346970227,-19037877553598949),(8610882487532388,10870289421420221),(-21757574346970227,-16318180760227671),(10378971922232012,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]),((911,2535,1,0),[(0,4716158501352293),(431528502873734856,438602740625763297),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,16395394075119012),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]),((911,2535,3,0),[(0,4716158501352293),(431528502873734856,438602740625763297),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,11090983096983944),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0911.rows batchQueries = true := by native_decide
theorem linksP911L1704S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L1704S5O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L1704S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP911L1734S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L1734S0O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L1734S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP911L2417S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2417S0O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2417S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP911L2417S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2417S1O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2417S1O0.localLedger at h
  simp at h
theorem linksP911L2417S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2417S2O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2417S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP911L2417S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2417S3O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2417S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP911L2417S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2417S4O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2417S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP911L2417S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2417S5O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2417S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP911L2417S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2417S7O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2417S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP911L2429S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2429S0O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2429S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP911L2429S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2429S1O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2429S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP911L2535S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2535S0O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2535S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP911L2535S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2535S1O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2535S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP911L2535S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2535S2O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2535S2O0.localLedger at h
  simp at h
theorem linksP911L2535S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2535S3O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2535S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP911L2535S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L2535S4O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L2535S4O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0911Block0001
