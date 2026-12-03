import Cloud.Route.Crop.HistoricalPart0608
import Cloud.Route.Crop.HistoricalPart0609
import Cloud.Route.Crop.HistoricalPart0610
import Cloud.Route.Crop.HistoricalPart0611
import Cloud.Route.Crop.HistoricalPart0612
import Cloud.Route.Crop.HistoricalPart0613
import Cloud.Route.Crop.HistoricalPart0614
import Cloud.Route.Crop.HistoricalPart0615
import Cloud.Route.Crop.HistoricalPart0616
import Cloud.Route.Crop.HistoricalPart0617
import Cloud.Route.Crop.HistoricalPart0618
import Cloud.Route.Crop.HistoricalPart0619
import Cloud.Route.Crop.HistoricalPart0620
import Cloud.Route.Crop.HistoricalPart0621
import Cloud.Route.Crop.HistoricalPart0622
import Cloud.Route.Crop.HistoricalPart0623
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0038
theorem good : CloudAdaptive.Good mixedView stationaryView [608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623] := by
  apply CloudAdaptive.good_cons HistoricalPart0608.partOK
  apply CloudAdaptive.good_cons HistoricalPart0609.partOK
  apply CloudAdaptive.good_cons HistoricalPart0610.partOK
  apply CloudAdaptive.good_cons HistoricalPart0611.partOK
  apply CloudAdaptive.good_cons HistoricalPart0612.partOK
  apply CloudAdaptive.good_cons HistoricalPart0613.partOK
  apply CloudAdaptive.good_cons HistoricalPart0614.partOK
  apply CloudAdaptive.good_cons HistoricalPart0615.partOK
  apply CloudAdaptive.good_cons HistoricalPart0616.partOK
  apply CloudAdaptive.good_cons HistoricalPart0617.partOK
  apply CloudAdaptive.good_cons HistoricalPart0618.partOK
  apply CloudAdaptive.good_cons HistoricalPart0619.partOK
  apply CloudAdaptive.good_cons HistoricalPart0620.partOK
  apply CloudAdaptive.good_cons HistoricalPart0621.partOK
  apply CloudAdaptive.good_cons HistoricalPart0622.partOK
  apply CloudAdaptive.good_cons HistoricalPart0623.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0038
