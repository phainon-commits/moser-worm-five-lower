import Cloud.Route.Crop.HistoricalPart0992
import Cloud.Route.Crop.HistoricalPart0993
import Cloud.Route.Crop.HistoricalPart0994
import Cloud.Route.Crop.HistoricalPart0995
import Cloud.Route.Crop.HistoricalPart0996
import Cloud.Route.Crop.HistoricalPart0997
import Cloud.Route.Crop.HistoricalPart0998
import Cloud.Route.Crop.HistoricalPart0999
import Cloud.Route.Crop.HistoricalPart1000
import Cloud.Route.Crop.HistoricalPart1001
import Cloud.Route.Crop.HistoricalPart1002
import Cloud.Route.Crop.HistoricalPart1003
import Cloud.Route.Crop.HistoricalPart1004
import Cloud.Route.Crop.HistoricalPart1005
import Cloud.Route.Crop.HistoricalPart1006
import Cloud.Route.Crop.HistoricalPart1007
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0062
theorem good : CloudAdaptive.Good mixedView stationaryView [992,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,1005,1006,1007] := by
  apply CloudAdaptive.good_cons HistoricalPart0992.partOK
  apply CloudAdaptive.good_cons HistoricalPart0993.partOK
  apply CloudAdaptive.good_cons HistoricalPart0994.partOK
  apply CloudAdaptive.good_cons HistoricalPart0995.partOK
  apply CloudAdaptive.good_cons HistoricalPart0996.partOK
  apply CloudAdaptive.good_cons HistoricalPart0997.partOK
  apply CloudAdaptive.good_cons HistoricalPart0998.partOK
  apply CloudAdaptive.good_cons HistoricalPart0999.partOK
  apply CloudAdaptive.good_cons HistoricalPart1000.partOK
  apply CloudAdaptive.good_cons HistoricalPart1001.partOK
  apply CloudAdaptive.good_cons HistoricalPart1002.partOK
  apply CloudAdaptive.good_cons HistoricalPart1003.partOK
  apply CloudAdaptive.good_cons HistoricalPart1004.partOK
  apply CloudAdaptive.good_cons HistoricalPart1005.partOK
  apply CloudAdaptive.good_cons HistoricalPart1006.partOK
  apply CloudAdaptive.good_cons HistoricalPart1007.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0062
