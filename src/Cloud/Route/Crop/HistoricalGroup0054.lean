import Cloud.Route.Crop.HistoricalPart0864
import Cloud.Route.Crop.HistoricalPart0865
import Cloud.Route.Crop.HistoricalPart0866
import Cloud.Route.Crop.HistoricalPart0867
import Cloud.Route.Crop.HistoricalPart0868
import Cloud.Route.Crop.HistoricalPart0869
import Cloud.Route.Crop.HistoricalPart0870
import Cloud.Route.Crop.HistoricalPart0871
import Cloud.Route.Crop.HistoricalPart0872
import Cloud.Route.Crop.HistoricalPart0873
import Cloud.Route.Crop.HistoricalPart0874
import Cloud.Route.Crop.HistoricalPart0875
import Cloud.Route.Crop.HistoricalPart0876
import Cloud.Route.Crop.HistoricalPart0877
import Cloud.Route.Crop.HistoricalPart0878
import Cloud.Route.Crop.HistoricalPart0879
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0054
theorem good : CloudAdaptive.Good mixedView stationaryView [864,865,866,867,868,869,870,871,872,873,874,875,876,877,878,879] := by
  apply CloudAdaptive.good_cons HistoricalPart0864.partOK
  apply CloudAdaptive.good_cons HistoricalPart0865.partOK
  apply CloudAdaptive.good_cons HistoricalPart0866.partOK
  apply CloudAdaptive.good_cons HistoricalPart0867.partOK
  apply CloudAdaptive.good_cons HistoricalPart0868.partOK
  apply CloudAdaptive.good_cons HistoricalPart0869.partOK
  apply CloudAdaptive.good_cons HistoricalPart0870.partOK
  apply CloudAdaptive.good_cons HistoricalPart0871.partOK
  apply CloudAdaptive.good_cons HistoricalPart0872.partOK
  apply CloudAdaptive.good_cons HistoricalPart0873.partOK
  apply CloudAdaptive.good_cons HistoricalPart0874.partOK
  apply CloudAdaptive.good_cons HistoricalPart0875.partOK
  apply CloudAdaptive.good_cons HistoricalPart0876.partOK
  apply CloudAdaptive.good_cons HistoricalPart0877.partOK
  apply CloudAdaptive.good_cons HistoricalPart0878.partOK
  apply CloudAdaptive.good_cons HistoricalPart0879.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0054
