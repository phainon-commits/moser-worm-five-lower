import Cloud.Route.Crop.HashPart0768
import Cloud.Route.Crop.HistoricalPart0769
import Cloud.Route.Crop.HistoricalPart0770
import Cloud.Route.Crop.HistoricalPart0771
import Cloud.Route.Crop.HistoricalPart0772
import Cloud.Route.Crop.HistoricalPart0773
import Cloud.Route.Crop.HistoricalPart0774
import Cloud.Route.Crop.HistoricalPart0775
import Cloud.Route.Crop.HistoricalPart0776
import Cloud.Route.Crop.HistoricalPart0777
import Cloud.Route.Crop.HistoricalPart0778
import Cloud.Route.Crop.HistoricalPart0779
import Cloud.Route.Crop.HistoricalPart0780
import Cloud.Route.Crop.HistoricalPart0781
import Cloud.Route.Crop.HistoricalPart0782
import Cloud.Route.Crop.HistoricalPart0783
open WormCoverage.Historical.Upstream
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HashHistoricalGroup0048
theorem good : CloudAdaptive.Good mixedView stationaryView [768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,783] := by
  apply CloudAdaptive.good_cons HashPart0768.partOK
  apply CloudAdaptive.good_cons HistoricalPart0769.partOK
  apply CloudAdaptive.good_cons HistoricalPart0770.partOK
  apply CloudAdaptive.good_cons HistoricalPart0771.partOK
  apply CloudAdaptive.good_cons HistoricalPart0772.partOK
  apply CloudAdaptive.good_cons HistoricalPart0773.partOK
  apply CloudAdaptive.good_cons HistoricalPart0774.partOK
  apply CloudAdaptive.good_cons HistoricalPart0775.partOK
  apply CloudAdaptive.good_cons HistoricalPart0776.partOK
  apply CloudAdaptive.good_cons HistoricalPart0777.partOK
  apply CloudAdaptive.good_cons HistoricalPart0778.partOK
  apply CloudAdaptive.good_cons HistoricalPart0779.partOK
  apply CloudAdaptive.good_cons HistoricalPart0780.partOK
  apply CloudAdaptive.good_cons HistoricalPart0781.partOK
  apply CloudAdaptive.good_cons HistoricalPart0782.partOK
  apply CloudAdaptive.good_cons HistoricalPart0783.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HashHistoricalGroup0048
