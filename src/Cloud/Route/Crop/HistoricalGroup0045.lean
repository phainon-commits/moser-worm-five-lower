import Cloud.Route.Crop.HistoricalPart0720
import Cloud.Route.Crop.HistoricalPart0721
import Cloud.Route.Crop.HistoricalPart0722
import Cloud.Route.Crop.HistoricalPart0723
import Cloud.Route.Crop.HistoricalPart0724
import Cloud.Route.Crop.HistoricalPart0725
import Cloud.Route.Crop.HistoricalPart0726
import Cloud.Route.Crop.HistoricalPart0727
import Cloud.Route.Crop.HistoricalPart0728
import Cloud.Route.Crop.HistoricalPart0729
import Cloud.Route.Crop.HistoricalPart0730
import Cloud.Route.Crop.HistoricalPart0731
import Cloud.Route.Crop.HistoricalPart0732
import Cloud.Route.Crop.HistoricalPart0733
import Cloud.Route.Crop.HistoricalPart0734
import Cloud.Route.Crop.HistoricalPart0735
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0045
theorem good : CloudAdaptive.Good mixedView stationaryView [720,721,722,723,724,725,726,727,728,729,730,731,732,733,734,735] := by
  apply CloudAdaptive.good_cons HistoricalPart0720.partOK
  apply CloudAdaptive.good_cons HistoricalPart0721.partOK
  apply CloudAdaptive.good_cons HistoricalPart0722.partOK
  apply CloudAdaptive.good_cons HistoricalPart0723.partOK
  apply CloudAdaptive.good_cons HistoricalPart0724.partOK
  apply CloudAdaptive.good_cons HistoricalPart0725.partOK
  apply CloudAdaptive.good_cons HistoricalPart0726.partOK
  apply CloudAdaptive.good_cons HistoricalPart0727.partOK
  apply CloudAdaptive.good_cons HistoricalPart0728.partOK
  apply CloudAdaptive.good_cons HistoricalPart0729.partOK
  apply CloudAdaptive.good_cons HistoricalPart0730.partOK
  apply CloudAdaptive.good_cons HistoricalPart0731.partOK
  apply CloudAdaptive.good_cons HistoricalPart0732.partOK
  apply CloudAdaptive.good_cons HistoricalPart0733.partOK
  apply CloudAdaptive.good_cons HistoricalPart0734.partOK
  apply CloudAdaptive.good_cons HistoricalPart0735.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0045
