import Cloud.Route.Crop.HistoricalPart0960
import Cloud.Route.Crop.HistoricalPart0961
import Cloud.Route.Crop.HistoricalPart0962
import Cloud.Route.Crop.HistoricalPart0963
import Cloud.Route.Crop.HistoricalPart0964
import Cloud.Route.Crop.HistoricalPart0965
import Cloud.Route.Crop.HistoricalPart0966
import Cloud.Route.Crop.HistoricalPart0967
import Cloud.Route.Crop.HistoricalPart0968
import Cloud.Route.Crop.HistoricalPart0969
import Cloud.Route.Crop.HistoricalPart0970
import Cloud.Route.Crop.HistoricalPart0971
import Cloud.Route.Crop.HistoricalPart0972
import Cloud.Route.Crop.HistoricalPart0973
import Cloud.Route.Crop.HistoricalPart0974
import Cloud.Route.Crop.HistoricalPart0975
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0060
theorem good : CloudAdaptive.Good mixedView stationaryView [960,961,962,963,964,965,966,967,968,969,970,971,972,973,974,975] := by
  apply CloudAdaptive.good_cons HistoricalPart0960.partOK
  apply CloudAdaptive.good_cons HistoricalPart0961.partOK
  apply CloudAdaptive.good_cons HistoricalPart0962.partOK
  apply CloudAdaptive.good_cons HistoricalPart0963.partOK
  apply CloudAdaptive.good_cons HistoricalPart0964.partOK
  apply CloudAdaptive.good_cons HistoricalPart0965.partOK
  apply CloudAdaptive.good_cons HistoricalPart0966.partOK
  apply CloudAdaptive.good_cons HistoricalPart0967.partOK
  apply CloudAdaptive.good_cons HistoricalPart0968.partOK
  apply CloudAdaptive.good_cons HistoricalPart0969.partOK
  apply CloudAdaptive.good_cons HistoricalPart0970.partOK
  apply CloudAdaptive.good_cons HistoricalPart0971.partOK
  apply CloudAdaptive.good_cons HistoricalPart0972.partOK
  apply CloudAdaptive.good_cons HistoricalPart0973.partOK
  apply CloudAdaptive.good_cons HistoricalPart0974.partOK
  apply CloudAdaptive.good_cons HistoricalPart0975.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0060
