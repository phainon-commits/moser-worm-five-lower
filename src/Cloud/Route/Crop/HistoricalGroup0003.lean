import Cloud.Route.Crop.HistoricalPart0048
import Cloud.Route.Crop.HistoricalPart0049
import Cloud.Route.Crop.HistoricalPart0050
import Cloud.Route.Crop.HistoricalPart0051
import Cloud.Route.Crop.HistoricalPart0052
import Cloud.Route.Crop.HistoricalPart0053
import Cloud.Route.Crop.HistoricalPart0054
import Cloud.Route.Crop.HistoricalPart0055
import Cloud.Route.Crop.HistoricalPart0056
import Cloud.Route.Crop.HistoricalPart0057
import Cloud.Route.Crop.HistoricalPart0058
import Cloud.Route.Crop.HistoricalPart0059
import Cloud.Route.Crop.HistoricalPart0060
import Cloud.Route.Crop.HistoricalPart0061
import Cloud.Route.Crop.HistoricalPart0062
import Cloud.Route.Crop.HistoricalPart0063
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0003
theorem good : CloudAdaptive.Good mixedView stationaryView [48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63] := by
  apply CloudAdaptive.good_cons HistoricalPart0048.partOK
  apply CloudAdaptive.good_cons HistoricalPart0049.partOK
  apply CloudAdaptive.good_cons HistoricalPart0050.partOK
  apply CloudAdaptive.good_cons HistoricalPart0051.partOK
  apply CloudAdaptive.good_cons HistoricalPart0052.partOK
  apply CloudAdaptive.good_cons HistoricalPart0053.partOK
  apply CloudAdaptive.good_cons HistoricalPart0054.partOK
  apply CloudAdaptive.good_cons HistoricalPart0055.partOK
  apply CloudAdaptive.good_cons HistoricalPart0056.partOK
  apply CloudAdaptive.good_cons HistoricalPart0057.partOK
  apply CloudAdaptive.good_cons HistoricalPart0058.partOK
  apply CloudAdaptive.good_cons HistoricalPart0059.partOK
  apply CloudAdaptive.good_cons HistoricalPart0060.partOK
  apply CloudAdaptive.good_cons HistoricalPart0061.partOK
  apply CloudAdaptive.good_cons HistoricalPart0062.partOK
  apply CloudAdaptive.good_cons HistoricalPart0063.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0003
