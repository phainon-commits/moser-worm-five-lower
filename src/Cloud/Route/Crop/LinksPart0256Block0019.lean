import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0019
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0019
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,8951,11,0),[(56593902016227524,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-65892346292042),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((256,8951,12,0),[(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15530272762827470,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((256,8951,13,0),[(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15530285012618457,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((256,8951,14,0),[(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-16194564516503724,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((256,8951,15,0),[(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-14395332510236848,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((256,8951,17,0),[(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15530272762827470,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((256,8951,18,0),[(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15530272762827470,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((256,8951,19,0),[(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-16336904926038426,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((256,8951,20,0),[(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,-166415572278713),(-10878787173485114,0),(-14201461553477803,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((256,8967,0,0),[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16318180760227671,-13598483966856393),(-15563729824315221,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,8967,1,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21277108000868191,-16318180760227671),(-15069044353181680,-12916323731298583),(-13598483966856393,-10878787173485114),(-15691119003662993,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,8967,5,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-15199720799969462,-10878787173485114),(-15843558285002110,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,8967,7,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-16197064915016840,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,8967,8,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-14853131698982373,-12916323731298583),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,8967,10,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-14491483281417297,-12916323731298583),(-21707580067650772,-16318180760227671),(-16813499617612804,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L8951S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8951S10O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8951S10O0.localLedger at h
  simp at h
theorem linksP256L8951S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8951S11O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8951S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L8951S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8951S12O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8951S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L8951S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8951S13O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8951S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L8951S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8951S14O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8951S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L8951S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8951S15O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8951S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L8951S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8951S17O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8951S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L8951S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8951S18O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8951S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L8951S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8951S19O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8951S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L8951S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8951S20O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8951S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L8967S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8967S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8967S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L8967S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8967S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8967S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L8967S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8967S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8967S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L8967S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8967S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8967S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L8967S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8967S8O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8967S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP256L8967S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8967S10O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8967S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0019
