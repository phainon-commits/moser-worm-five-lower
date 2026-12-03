import Cloud.Route.Crop.HistoricalPart1008
import Cloud.Route.Crop.HistoricalPart1009
import Cloud.Route.Crop.HistoricalPart1010
import Cloud.Route.Crop.HistoricalPart1011
import Cloud.Route.Crop.HistoricalPart1012
import Cloud.Route.Crop.HistoricalPart1013
import Cloud.Route.Crop.HistoricalPart1014
import Cloud.Route.Crop.HistoricalPart1015
import Cloud.Route.Crop.HistoricalPart1016
import Cloud.Route.Crop.HistoricalPart1017
import Cloud.Route.Crop.HistoricalPart1018
import Cloud.Route.Crop.HistoricalPart1019
import Cloud.Route.Crop.HistoricalPart1020
import Cloud.Route.Crop.HistoricalPart1021
import Cloud.Route.Crop.HistoricalPart1022
import Cloud.Route.Crop.HistoricalPart1023
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0063
theorem good : CloudAdaptive.Good mixedView stationaryView [1008,1009,1010,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023] := by
  apply CloudAdaptive.good_cons HistoricalPart1008.partOK
  apply CloudAdaptive.good_cons HistoricalPart1009.partOK
  apply CloudAdaptive.good_cons HistoricalPart1010.partOK
  apply CloudAdaptive.good_cons HistoricalPart1011.partOK
  apply CloudAdaptive.good_cons HistoricalPart1012.partOK
  apply CloudAdaptive.good_cons HistoricalPart1013.partOK
  apply CloudAdaptive.good_cons HistoricalPart1014.partOK
  apply CloudAdaptive.good_cons HistoricalPart1015.partOK
  apply CloudAdaptive.good_cons HistoricalPart1016.partOK
  apply CloudAdaptive.good_cons HistoricalPart1017.partOK
  apply CloudAdaptive.good_cons HistoricalPart1018.partOK
  apply CloudAdaptive.good_cons HistoricalPart1019.partOK
  apply CloudAdaptive.good_cons HistoricalPart1020.partOK
  apply CloudAdaptive.good_cons HistoricalPart1021.partOK
  apply CloudAdaptive.good_cons HistoricalPart1022.partOK
  apply CloudAdaptive.good_cons HistoricalPart1023.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0063
