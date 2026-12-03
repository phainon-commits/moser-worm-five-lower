import Cloud.Route.Crop.HistoricalPart0976
import Cloud.Route.Crop.HistoricalPart0977
import Cloud.Route.Crop.HistoricalPart0978
import Cloud.Route.Crop.HistoricalPart0979
import Cloud.Route.Crop.HistoricalPart0980
import Cloud.Route.Crop.HistoricalPart0981
import Cloud.Route.Crop.HistoricalPart0982
import Cloud.Route.Crop.HistoricalPart0983
import Cloud.Route.Crop.HistoricalPart0984
import Cloud.Route.Crop.HistoricalPart0985
import Cloud.Route.Crop.HistoricalPart0986
import Cloud.Route.Crop.HistoricalPart0987
import Cloud.Route.Crop.HistoricalPart0988
import Cloud.Route.Crop.HistoricalPart0989
import Cloud.Route.Crop.HistoricalPart0990
import Cloud.Route.Crop.HistoricalPart0991
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0061
theorem good : CloudAdaptive.Good mixedView stationaryView [976,977,978,979,980,981,982,983,984,985,986,987,988,989,990,991] := by
  apply CloudAdaptive.good_cons HistoricalPart0976.partOK
  apply CloudAdaptive.good_cons HistoricalPart0977.partOK
  apply CloudAdaptive.good_cons HistoricalPart0978.partOK
  apply CloudAdaptive.good_cons HistoricalPart0979.partOK
  apply CloudAdaptive.good_cons HistoricalPart0980.partOK
  apply CloudAdaptive.good_cons HistoricalPart0981.partOK
  apply CloudAdaptive.good_cons HistoricalPart0982.partOK
  apply CloudAdaptive.good_cons HistoricalPart0983.partOK
  apply CloudAdaptive.good_cons HistoricalPart0984.partOK
  apply CloudAdaptive.good_cons HistoricalPart0985.partOK
  apply CloudAdaptive.good_cons HistoricalPart0986.partOK
  apply CloudAdaptive.good_cons HistoricalPart0987.partOK
  apply CloudAdaptive.good_cons HistoricalPart0988.partOK
  apply CloudAdaptive.good_cons HistoricalPart0989.partOK
  apply CloudAdaptive.good_cons HistoricalPart0990.partOK
  apply CloudAdaptive.good_cons HistoricalPart0991.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0061
