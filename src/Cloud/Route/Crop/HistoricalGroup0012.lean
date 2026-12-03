import Cloud.Route.Crop.HistoricalPart0192
import Cloud.Route.Crop.HistoricalPart0193
import Cloud.Route.Crop.HistoricalPart0194
import Cloud.Route.Crop.HistoricalPart0195
import Cloud.Route.Crop.HistoricalPart0196
import Cloud.Route.Crop.HistoricalPart0197
import Cloud.Route.Crop.HistoricalPart0198
import Cloud.Route.Crop.HistoricalPart0199
import Cloud.Route.Crop.HistoricalPart0200
import Cloud.Route.Crop.HistoricalPart0201
import Cloud.Route.Crop.HistoricalPart0202
import Cloud.Route.Crop.HistoricalPart0203
import Cloud.Route.Crop.HistoricalPart0204
import Cloud.Route.Crop.HistoricalPart0205
import Cloud.Route.Crop.HistoricalPart0206
import Cloud.Route.Crop.HistoricalPart0207
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0012
theorem good : CloudAdaptive.Good mixedView stationaryView [192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207] := by
  apply CloudAdaptive.good_cons HistoricalPart0192.partOK
  apply CloudAdaptive.good_cons HistoricalPart0193.partOK
  apply CloudAdaptive.good_cons HistoricalPart0194.partOK
  apply CloudAdaptive.good_cons HistoricalPart0195.partOK
  apply CloudAdaptive.good_cons HistoricalPart0196.partOK
  apply CloudAdaptive.good_cons HistoricalPart0197.partOK
  apply CloudAdaptive.good_cons HistoricalPart0198.partOK
  apply CloudAdaptive.good_cons HistoricalPart0199.partOK
  apply CloudAdaptive.good_cons HistoricalPart0200.partOK
  apply CloudAdaptive.good_cons HistoricalPart0201.partOK
  apply CloudAdaptive.good_cons HistoricalPart0202.partOK
  apply CloudAdaptive.good_cons HistoricalPart0203.partOK
  apply CloudAdaptive.good_cons HistoricalPart0204.partOK
  apply CloudAdaptive.good_cons HistoricalPart0205.partOK
  apply CloudAdaptive.good_cons HistoricalPart0206.partOK
  apply CloudAdaptive.good_cons HistoricalPart0207.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0012
