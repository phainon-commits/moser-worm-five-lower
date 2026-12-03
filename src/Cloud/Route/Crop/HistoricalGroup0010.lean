import Cloud.Route.Crop.HistoricalPart0160
import Cloud.Route.Crop.HistoricalPart0161
import Cloud.Route.Crop.HistoricalPart0162
import Cloud.Route.Crop.HistoricalPart0163
import Cloud.Route.Crop.HistoricalPart0164
import Cloud.Route.Crop.HistoricalPart0165
import Cloud.Route.Crop.HistoricalPart0166
import Cloud.Route.Crop.HistoricalPart0167
import Cloud.Route.Crop.HistoricalPart0168
import Cloud.Route.Crop.HistoricalPart0169
import Cloud.Route.Crop.HistoricalPart0170
import Cloud.Route.Crop.HistoricalPart0171
import Cloud.Route.Crop.HistoricalPart0172
import Cloud.Route.Crop.HistoricalPart0173
import Cloud.Route.Crop.HistoricalPart0174
import Cloud.Route.Crop.HistoricalPart0175
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0010
theorem good : CloudAdaptive.Good mixedView stationaryView [160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175] := by
  apply CloudAdaptive.good_cons HistoricalPart0160.partOK
  apply CloudAdaptive.good_cons HistoricalPart0161.partOK
  apply CloudAdaptive.good_cons HistoricalPart0162.partOK
  apply CloudAdaptive.good_cons HistoricalPart0163.partOK
  apply CloudAdaptive.good_cons HistoricalPart0164.partOK
  apply CloudAdaptive.good_cons HistoricalPart0165.partOK
  apply CloudAdaptive.good_cons HistoricalPart0166.partOK
  apply CloudAdaptive.good_cons HistoricalPart0167.partOK
  apply CloudAdaptive.good_cons HistoricalPart0168.partOK
  apply CloudAdaptive.good_cons HistoricalPart0169.partOK
  apply CloudAdaptive.good_cons HistoricalPart0170.partOK
  apply CloudAdaptive.good_cons HistoricalPart0171.partOK
  apply CloudAdaptive.good_cons HistoricalPart0172.partOK
  apply CloudAdaptive.good_cons HistoricalPart0173.partOK
  apply CloudAdaptive.good_cons HistoricalPart0174.partOK
  apply CloudAdaptive.good_cons HistoricalPart0175.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0010
