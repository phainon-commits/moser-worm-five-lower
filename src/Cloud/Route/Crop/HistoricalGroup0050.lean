import Cloud.Route.Crop.HistoricalPart0800
import Cloud.Route.Crop.HistoricalPart0801
import Cloud.Route.Crop.HistoricalPart0802
import Cloud.Route.Crop.HistoricalPart0803
import Cloud.Route.Crop.HistoricalPart0804
import Cloud.Route.Crop.HistoricalPart0805
import Cloud.Route.Crop.HistoricalPart0806
import Cloud.Route.Crop.HistoricalPart0807
import Cloud.Route.Crop.HistoricalPart0808
import Cloud.Route.Crop.HistoricalPart0809
import Cloud.Route.Crop.HistoricalPart0810
import Cloud.Route.Crop.HistoricalPart0811
import Cloud.Route.Crop.HistoricalPart0812
import Cloud.Route.Crop.HistoricalPart0813
import Cloud.Route.Crop.HistoricalPart0814
import Cloud.Route.Crop.HistoricalPart0815
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0050
theorem good : CloudAdaptive.Good mixedView stationaryView [800,801,802,803,804,805,806,807,808,809,810,811,812,813,814,815] := by
  apply CloudAdaptive.good_cons HistoricalPart0800.partOK
  apply CloudAdaptive.good_cons HistoricalPart0801.partOK
  apply CloudAdaptive.good_cons HistoricalPart0802.partOK
  apply CloudAdaptive.good_cons HistoricalPart0803.partOK
  apply CloudAdaptive.good_cons HistoricalPart0804.partOK
  apply CloudAdaptive.good_cons HistoricalPart0805.partOK
  apply CloudAdaptive.good_cons HistoricalPart0806.partOK
  apply CloudAdaptive.good_cons HistoricalPart0807.partOK
  apply CloudAdaptive.good_cons HistoricalPart0808.partOK
  apply CloudAdaptive.good_cons HistoricalPart0809.partOK
  apply CloudAdaptive.good_cons HistoricalPart0810.partOK
  apply CloudAdaptive.good_cons HistoricalPart0811.partOK
  apply CloudAdaptive.good_cons HistoricalPart0812.partOK
  apply CloudAdaptive.good_cons HistoricalPart0813.partOK
  apply CloudAdaptive.good_cons HistoricalPart0814.partOK
  apply CloudAdaptive.good_cons HistoricalPart0815.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0050
