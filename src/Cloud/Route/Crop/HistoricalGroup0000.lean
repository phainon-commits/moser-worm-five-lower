import Cloud.Route.Crop.HistoricalPart0000
import Cloud.Route.Crop.HistoricalPart0001
import Cloud.Route.Crop.HistoricalPart0002
import Cloud.Route.Crop.HistoricalPart0003
import Cloud.Route.Crop.HistoricalPart0004
import Cloud.Route.Crop.HistoricalPart0005
import Cloud.Route.Crop.HistoricalPart0006
import Cloud.Route.Crop.HistoricalPart0007
import Cloud.Route.Crop.HistoricalPart0008
import Cloud.Route.Crop.HistoricalPart0009
import Cloud.Route.Crop.HistoricalPart0010
import Cloud.Route.Crop.HistoricalPart0011
import Cloud.Route.Crop.HistoricalPart0012
import Cloud.Route.Crop.HistoricalPart0013
import Cloud.Route.Crop.HistoricalPart0014
import Cloud.Route.Crop.HistoricalPart0015
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0000
theorem good : CloudAdaptive.Good mixedView stationaryView [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := by
  apply CloudAdaptive.good_cons HistoricalPart0000.partOK
  apply CloudAdaptive.good_cons HistoricalPart0001.partOK
  apply CloudAdaptive.good_cons HistoricalPart0002.partOK
  apply CloudAdaptive.good_cons HistoricalPart0003.partOK
  apply CloudAdaptive.good_cons HistoricalPart0004.partOK
  apply CloudAdaptive.good_cons HistoricalPart0005.partOK
  apply CloudAdaptive.good_cons HistoricalPart0006.partOK
  apply CloudAdaptive.good_cons HistoricalPart0007.partOK
  apply CloudAdaptive.good_cons HistoricalPart0008.partOK
  apply CloudAdaptive.good_cons HistoricalPart0009.partOK
  apply CloudAdaptive.good_cons HistoricalPart0010.partOK
  apply CloudAdaptive.good_cons HistoricalPart0011.partOK
  apply CloudAdaptive.good_cons HistoricalPart0012.partOK
  apply CloudAdaptive.good_cons HistoricalPart0013.partOK
  apply CloudAdaptive.good_cons HistoricalPart0014.partOK
  apply CloudAdaptive.good_cons HistoricalPart0015.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0000
