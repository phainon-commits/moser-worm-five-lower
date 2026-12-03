import Cloud.Route.Crop.HistoricalPart0016
import Cloud.Route.Crop.HistoricalPart0017
import Cloud.Route.Crop.HistoricalPart0018
import Cloud.Route.Crop.HistoricalPart0019
import Cloud.Route.Crop.HistoricalPart0020
import Cloud.Route.Crop.HistoricalPart0021
import Cloud.Route.Crop.HistoricalPart0022
import Cloud.Route.Crop.HistoricalPart0023
import Cloud.Route.Crop.HistoricalPart0024
import Cloud.Route.Crop.HistoricalPart0025
import Cloud.Route.Crop.HistoricalPart0026
import Cloud.Route.Crop.HistoricalPart0027
import Cloud.Route.Crop.HistoricalPart0028
import Cloud.Route.Crop.HistoricalPart0029
import Cloud.Route.Crop.HistoricalPart0030
import Cloud.Route.Crop.HistoricalPart0031
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0001
theorem good : CloudAdaptive.Good mixedView stationaryView [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] := by
  apply CloudAdaptive.good_cons HistoricalPart0016.partOK
  apply CloudAdaptive.good_cons HistoricalPart0017.partOK
  apply CloudAdaptive.good_cons HistoricalPart0018.partOK
  apply CloudAdaptive.good_cons HistoricalPart0019.partOK
  apply CloudAdaptive.good_cons HistoricalPart0020.partOK
  apply CloudAdaptive.good_cons HistoricalPart0021.partOK
  apply CloudAdaptive.good_cons HistoricalPart0022.partOK
  apply CloudAdaptive.good_cons HistoricalPart0023.partOK
  apply CloudAdaptive.good_cons HistoricalPart0024.partOK
  apply CloudAdaptive.good_cons HistoricalPart0025.partOK
  apply CloudAdaptive.good_cons HistoricalPart0026.partOK
  apply CloudAdaptive.good_cons HistoricalPart0027.partOK
  apply CloudAdaptive.good_cons HistoricalPart0028.partOK
  apply CloudAdaptive.good_cons HistoricalPart0029.partOK
  apply CloudAdaptive.good_cons HistoricalPart0030.partOK
  apply CloudAdaptive.good_cons HistoricalPart0031.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0001
