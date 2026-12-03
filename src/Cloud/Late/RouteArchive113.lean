import Cloud.Late.Route
import Cloud.Late.Archive113
open WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate

theorem carriesFromArchives (archive : Archived113.ArchiveProofs)
    (other113 : Archived113.OtherLeaves)
    (other : Gaps04 ∧ Gaps07 ∧ Gaps08 ∧ Gaps10 ∧ Gaps14 ∧ Gaps15 ∧ Gaps18 ∧
       Gaps19 ∧ Gaps23 ∧ Gaps24 ∧ Gaps28 ∧ Gaps31 ∧ True) :
    SemanticRoute.Carries stationaryView.lookup frozen :=
  carries ⟨⟨Archived113.fill archive other113, True.intro⟩,other⟩

end FifthStrict.CloudLate
