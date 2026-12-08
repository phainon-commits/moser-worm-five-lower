import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0508Block0001
import Cloud.Route.Crop.Target0508
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0508Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((508,58,1,0),[(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(1476531438855240,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,58,2,0),[(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(1875289517349849,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,58,3,0),[(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(3070898661240705,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,58,4,0),[(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(177330856623579,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,58,7,0),[(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(25645297718098,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,58,8,0),[(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(1021157708725032,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,58,9,0),[(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(1455291021860680,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,58,10,0),[(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8358376825352801),(10878787173485113,16318180760227669),(5315628904374892,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,58,11,0),[(0,4716158501352293),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(1769185430704941,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,58,12,0),[(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(3164779618208960,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,58,18,0),[(0,4716158501352293),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(825612854056486,4675598222035269),(16318180760227669,21757574346970226),(8610882487532388,9799948081308660),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((508,73,0,0),[(0,2358079250676146),(113187804032455044,120262041784483484),(219301370312881648,226375608064910089),(19037877553598947,21757574346970226),(2152720621883097,4305441243766194),(13598483966856391,16318180760227669),(769544119559634,4305441243766194),(5439393586742556,6119317785085375),(-2152720621883098,0)]),((508,73,1,0),[(0,2358079250676146),(113187804032455044,120262041784483484),(219301370312881648,226375608064910089),(19037877553598947,21757574346970226),(2152720621883097,4305441243766194),(10878787173485113,13598483966856391),(995761730282305,4305441243766194),(5439393586742556,6119317785085375),(-2152720621883098,0)]),((508,73,2,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(219301370312881648,226375608064910089),(16318180760227669,19037877553598947),(0,4096940433689629),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,6799241983428195),(-2152720621883098,0)]),((508,73,10,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(219301370312881648,226375608064910089),(16318180760227669,19037877553598947),(0,2929071301775554),(10878787173485113,16318180760227669),(619893467109784,4305441243766194),(5439393586742556,6799241983428195),(-2152720621883098,0)]),((508,73,11,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(219301370312881648,226375608064910089),(19037877553598947,21757574346970226),(0,3495661604847662),(10878787173485113,16318180760227669),(755809221560064,4305441243766194),(5439393586742556,6799241983428195),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0508.rows batchQueries = true := by native_decide
theorem linksP508L58S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L58S1O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L58S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP508L58S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L58S2O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L58S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP508L58S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L58S3O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L58S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP508L58S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L58S4O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L58S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP508L58S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L58S7O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L58S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP508L58S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L58S8O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L58S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP508L58S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L58S9O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L58S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP508L58S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L58S10O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L58S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP508L58S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L58S11O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L58S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP508L58S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L58S12O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L58S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP508L58S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L58S18O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L58S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP508L73S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L73S0O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L73S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP508L73S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L73S1O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L73S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP508L73S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L73S2O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L73S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP508L73S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L73S10O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L73S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP508L73S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P508L73S11O0.localLedger k = some b → Target0508.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P508L73S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0508Block0001
