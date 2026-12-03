import Cloud.Route.Crop.HistoricalPart0176
import Cloud.Route.Crop.HistoricalPart0177
import Cloud.Route.Crop.HistoricalPart0178
import Cloud.Route.Crop.HistoricalPart0179
import Cloud.Route.Crop.HistoricalPart0180
import Cloud.Route.Crop.HistoricalPart0181
import Cloud.Route.Crop.HistoricalPart0182
import Cloud.Route.Crop.HistoricalPart0183
import Cloud.Route.Crop.HistoricalPart0184
import Cloud.Route.Crop.HistoricalPart0185
import Cloud.Route.Crop.HistoricalPart0186
import Cloud.Route.Crop.HistoricalPart0187
import Cloud.Route.Crop.HistoricalPart0188
import Cloud.Route.Crop.HistoricalPart0189
import Cloud.Route.Crop.HistoricalPart0190
import Cloud.Route.Crop.HistoricalPart0191
open WormCoverage.Historical.Upstream
namespace FifthStrict.CloudRoute.Crop.HistoricalGroup0011
theorem good : CloudAdaptive.Good mixedView stationaryView [176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191] := by
  apply CloudAdaptive.good_cons HistoricalPart0176.partOK
  apply CloudAdaptive.good_cons HistoricalPart0177.partOK
  apply CloudAdaptive.good_cons HistoricalPart0178.partOK
  apply CloudAdaptive.good_cons HistoricalPart0179.partOK
  apply CloudAdaptive.good_cons HistoricalPart0180.partOK
  apply CloudAdaptive.good_cons HistoricalPart0181.partOK
  apply CloudAdaptive.good_cons HistoricalPart0182.partOK
  apply CloudAdaptive.good_cons HistoricalPart0183.partOK
  apply CloudAdaptive.good_cons HistoricalPart0184.partOK
  apply CloudAdaptive.good_cons HistoricalPart0185.partOK
  apply CloudAdaptive.good_cons HistoricalPart0186.partOK
  apply CloudAdaptive.good_cons HistoricalPart0187.partOK
  apply CloudAdaptive.good_cons HistoricalPart0188.partOK
  apply CloudAdaptive.good_cons HistoricalPart0189.partOK
  apply CloudAdaptive.good_cons HistoricalPart0190.partOK
  apply CloudAdaptive.good_cons HistoricalPart0191.partOK
  exact CloudAdaptive.good_nil _ _
end FifthStrict.CloudRoute.Crop.HistoricalGroup0011
