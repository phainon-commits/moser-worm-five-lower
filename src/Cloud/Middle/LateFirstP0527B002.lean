import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0527B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8264281136754313),(-21757574346970227,-16318180760227671),(8610882487532388,11534665482481499),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5]⟩,.terminal⟩] .done
def boxR01 : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8095863804513226),(-17678029156913310,-16318180760227671),(11563322787630382,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(0,4716158501352293),(317456419122276257,318340698841279812),(10611356628042660,11495636347046215),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(10777473475691846,12916323731298582),(-7139204082599607,-6799241983428197),(1076360310941548,1614540466412322)]
def boxR02L : Box := [(0,4716158501352293),(317456419122276257,317898558981778034),(10611356628042660,11495636347046215),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(10777473475691846,12916323731298582),(-7139204082599607,-6799241983428197),(1076360310941548,1614540466412322)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨15960245607549696,[7, 1, 11, 5, 12, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨48207133372073216,[9, 7, 1, 5]⟩,.terminal⟩,⟨⟨3995661810444288,[9, 1, 11, 5]⟩,.terminal⟩,⟨⟨3894553247860736,[9, 7, 1, 5, 12]⟩,.terminal⟩] .done
def boxR02R : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11495636347046215),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(10777473475691846,12916323731298582),(-7139204082599607,-6799241983428197),(1076360310941548,1614540466412322)]
def boxR02RL : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11053496487544437),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(10777473475691846,12916323731298582),(-7139204082599607,-6799241983428197),(1076360310941548,1614540466412322)]
def boxR02RLL : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11053496487544437),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(10777473475691846,12916323731298582),(-7139204082599607,-6969223033013902),(1076360310941548,1614540466412322)]
def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨15960245607549696,[7, 1, 11, 5, 12, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨48207133372073216,[9, 7, 1, 5]⟩,.terminal⟩,⟨⟨3995661810444288,[9, 1, 11, 5]⟩,.terminal⟩,⟨⟨3894553247860736,[9, 7, 1, 5, 12]⟩,.terminal⟩] .done
def boxR02RLR : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11053496487544437),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(10777473475691846,12916323731298582),(-6969223033013902,-6799241983428197),(1076360310941548,1614540466412322)]
def boxR02RLRL : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11053496487544437),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(10777473475691846,12916323731298582),(-6969223033013902,-6799241983428197),(1076360310941548,1614540466412322)]
def boxR02RLRLL : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11053496487544437),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-16318180760227671,-14958332363542032),(10777473475691846,12916323731298582),(-6969223033013902,-6799241983428197),(1076360310941548,1614540466412322)]
def boxR02RLRLLL : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11053496487544437),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-16318180760227671,-14958332363542032),(10777473475691846,12916323731298582),(-6969223033013902,-6799241983428197),(1076360310941548,1345450388676935)]
def boxR02RLRLLLL : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11053496487544437),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-16318180760227671,-15638256561884852),(10777473475691846,12916323731298582),(-6969223033013902,-6799241983428197),(1076360310941548,1345450388676935)]
def boxR02RLRLLLLL : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11053496487544437),(-19037877553598949,-17678029156913310),(6458161865649291,7534522176590839),(-16318180760227671,-15638256561884852),(10777473475691846,12916323731298582),(-6969223033013902,-6799241983428197),(1076360310941548,1345450388676935)]
def ruleR02RLRLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR02RLRLLLLR : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11053496487544437),(-19037877553598949,-17678029156913310),(7534522176590839,8610882487532388),(-16318180760227671,-15638256561884852),(10777473475691846,12916323731298582),(-6969223033013902,-6799241983428197),(1076360310941548,1345450388676935)]
def ruleR02RLRLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 4, 5]⟩,.terminal⟩] .done
def boxR02RLRLLLR : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11053496487544437),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-15638256561884852,-14958332363542032),(10777473475691846,12916323731298582),(-6969223033013902,-6799241983428197),(1076360310941548,1345450388676935)]
def boxR02RLRLLLRL : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11053496487544437),(-19037877553598949,-17678029156913310),(6458161865649291,7534522176590839),(-15638256561884852,-14958332363542032),(10777473475691846,12916323731298582),(-6969223033013902,-6799241983428197),(1076360310941548,1345450388676935)]
def boxR02RLRLLLRLL : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11053496487544437),(-19037877553598949,-17678029156913310),(6458161865649291,7534522176590839),(-15638256561884852,-14958332363542032),(10777473475691846,11846898603495214),(-6969223033013902,-6799241983428197),(1076360310941548,1345450388676935)]
def ruleR02RLRLLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 4, 5, 12]⟩,(.rotate 7 .terminal)⟩] .done
def boxR02RLRLLLRLR : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11053496487544437),(-19037877553598949,-17678029156913310),(6458161865649291,7534522176590839),(-15638256561884852,-14958332363542032),(11846898603495214,12916323731298582),(-6969223033013902,-6799241983428197),(1076360310941548,1345450388676935)]
def ruleR02RLRLLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 3, 10, 1, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR02RLRLLLRR : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11053496487544437),(-19037877553598949,-17678029156913310),(7534522176590839,8610882487532388),(-15638256561884852,-14958332363542032),(10777473475691846,12916323731298582),(-6969223033013902,-6799241983428197),(1076360310941548,1345450388676935)]
def ruleR02RLRLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done))
def boxR02RLRLLR : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11053496487544437),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-16318180760227671,-14958332363542032),(10777473475691846,12916323731298582),(-6969223033013902,-6799241983428197),(1345450388676935,1614540466412322)]
def ruleR02RLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR02RLRLR : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11053496487544437),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-14958332363542032,-13598483966856393),(10777473475691846,12916323731298582),(-6969223033013902,-6799241983428197),(1076360310941548,1614540466412322)]
def ruleR02RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 8, 4, 5, 12]⟩,(.rotate 7 .terminal)⟩] .done
def boxR02RLRR : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11053496487544437),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(10777473475691846,12916323731298582),(-6969223033013902,-6799241983428197),(1076360310941548,1614540466412322)]
def ruleR02RLRR : FullHigh.Rule := .corner [⟨⟨8100983599400960,[7, 1, 11, 5, 12, 9]⟩,.terminal⟩,⟨⟨47594149300404736,[9, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨16362461138122240,[12, 2, 7, 1, 4, 5]⟩,.terminal⟩] .done
def boxR02RR : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(11053496487544437,11495636347046215),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(10777473475691846,12916323731298582),(-7139204082599607,-6799241983428197),(1076360310941548,1614540466412322)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨15960245607549696,[7, 1, 11, 5, 12, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨48207133372073216,[9, 7, 1, 5]⟩,.terminal⟩,⟨⟨3995661810444288,[9, 1, 11, 5]⟩,.terminal⟩,⟨⟨3894553247860736,[9, 7, 1, 5, 12]⟩,.terminal⟩] .done
def boxR03 : Box := [(0,4716158501352293),(317456419122276257,318340698841279812),(10611356628042660,11495636347046215),(-16318180760227671,-13598483966856393),(6458161865649291,8562901497390354),(-16318180760227671,-13598483966856393),(12916323731298582,14289107366833956),(-7139204082599607,-6799241983428197),(1076360310941548,1614540466412322)]
def boxR03L : Box := [(0,4716158501352293),(317456419122276257,317898558981778034),(10611356628042660,11495636347046215),(-16318180760227671,-13598483966856393),(6458161865649291,8562901497390354),(-16318180760227671,-13598483966856393),(12916323731298582,14289107366833956),(-7139204082599607,-6799241983428197),(1076360310941548,1614540466412322)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨15960245607549696,[7, 1, 11, 5, 12, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨48207133372073216,[9, 7, 1, 5]⟩,.terminal⟩,⟨⟨3995661810444288,[9, 1, 11, 5]⟩,.terminal⟩,⟨⟨3894553247860736,[9, 7, 1, 5, 12]⟩,.terminal⟩] .done
def boxR03R : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11495636347046215),(-16318180760227671,-13598483966856393),(6458161865649291,8562901497390354),(-16318180760227671,-13598483966856393),(12916323731298582,14289107366833956),(-7139204082599607,-6799241983428197),(1076360310941548,1614540466412322)]
def boxR03RL : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11053496487544437),(-16318180760227671,-13598483966856393),(6458161865649291,8562901497390354),(-16318180760227671,-13598483966856393),(12916323731298582,14289107366833956),(-7139204082599607,-6799241983428197),(1076360310941548,1614540466412322)]
def boxR03RLL : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11053496487544437),(-16318180760227671,-13598483966856393),(6458161865649291,8562901497390354),(-16318180760227671,-13598483966856393),(12916323731298582,14289107366833956),(-7139204082599607,-6969223033013902),(1076360310941548,1614540466412322)]
def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨15960245607549696,[7, 1, 11, 5, 12, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨48207133372073216,[9, 7, 1, 5]⟩,.terminal⟩,⟨⟨3995661810444288,[9, 1, 11, 5]⟩,.terminal⟩,⟨⟨3894553247860736,[9, 7, 1, 5, 12]⟩,.terminal⟩] .done
def boxR03RLR : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11053496487544437),(-16318180760227671,-13598483966856393),(6458161865649291,8562901497390354),(-16318180760227671,-13598483966856393),(12916323731298582,14289107366833956),(-6969223033013902,-6799241983428197),(1076360310941548,1614540466412322)]
def boxR03RLRL : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11053496487544437),(-16318180760227671,-14958332363542032),(6458161865649291,8562901497390354),(-16318180760227671,-13598483966856393),(12916323731298582,14289107366833956),(-6969223033013902,-6799241983428197),(1076360310941548,1614540466412322)]
def ruleR03RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done
def boxR03RLRR : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(10611356628042660,11053496487544437),(-14958332363542032,-13598483966856393),(6458161865649291,8562901497390354),(-16318180760227671,-13598483966856393),(12916323731298582,14289107366833956),(-6969223033013902,-6799241983428197),(1076360310941548,1614540466412322)]
def ruleR03RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR03RR : Box := [(0,4716158501352293),(317898558981778034,318340698841279812),(11053496487544437,11495636347046215),(-16318180760227671,-13598483966856393),(6458161865649291,8562901497390354),(-16318180760227671,-13598483966856393),(12916323731298582,14289107366833956),(-7139204082599607,-6799241983428197),(1076360310941548,1614540466412322)]
def ruleR03RR : FullHigh.Rule := .corner [⟨⟨15960245607549696,[7, 1, 11, 5, 12, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨48207133372073216,[9, 7, 1, 5]⟩,.terminal⟩,⟨⟨3995661810444288,[9, 1, 11, 5]⟩,.terminal⟩,⟨⟨3894553247860736,[9, 7, 1, 5, 12]⟩,.terminal⟩] .done
def boxR04 : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-6119317785085377,-5439393586742557),(0,2152720621883097)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 8, 5]⟩,.terminal⟩] .done
def boxR05 : Box := [(0,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,12379916066049770),(-19037877553598949,-17057171018763341),(10763603109415485,11767504465520315),(-13598483966856393,-12238635570170754),(13714058222797734,14941261018794521),(-6119317785085377,-5439393586742557),(1299070878562393,2152720621883097)]
def boxR05L : Box := [(0,4716158501352293),(313035020527258482,313919300246262037),(10611356628042660,12379916066049770),(-19037877553598949,-17057171018763341),(10763603109415485,11767504465520315),(-13598483966856393,-12238635570170754),(13714058222797734,14941261018794521),(-6119317785085377,-5439393586742557),(1299070878562393,2152720621883097)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨53431580962729472,[9, 7, 1, 5]⟩,.terminal⟩,⟨⟨2728694564090624,[9, 1, 11, 5]⟩,.terminal⟩,⟨⟨15897318511107840,[9, 7, 1, 11, 5]⟩,.terminal⟩] .done
def boxR05R : Box := [(0,4716158501352293),(313919300246262037,314803579965265592),(10611356628042660,12379916066049770),(-19037877553598949,-17057171018763341),(10763603109415485,11767504465520315),(-13598483966856393,-12238635570170754),(13714058222797734,14941261018794521),(-6119317785085377,-5439393586742557),(1299070878562393,2152720621883097)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 8, 4, 5, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10687585950585174),(-13598483966856393,-10878787173485114),(12916323731298582,13876619434371360),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 5, 12]⟩,.terminal⟩] .done
def boxR07 : Box := [(0,4716158501352293),(313919300246262037,314803579965265592),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,9365793150894800),(-16318180760227671,-13598483966856393),(11432167878418188,12608746611723628),(-7139204082599607,-6799241983428197),(2152720621883097,4305441243766194)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 4, 12]⟩,.terminal⟩] .done
def boxR08 : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(9162825643464406,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15564652882094847),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨35199794023016448,[9, 0, 7, 1, 5]⟩,.terminal⟩,⟨⟨22965861554123264,[8, 5, 12, 9, 2, 1]⟩,.terminal⟩,⟨⟨13891938460788224,[8, 5, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR09 : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9114348176499450,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15564652882094847),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR10 : Box := [(0,4716158501352293),(325414936593308252,332489174345336692),(0,7074237752028440),(-21757574346970227,-19037877553598949),(5381801554707742,6458161865649291),(-16318180760227671,-13598483966856393),(8610882487532388,12730043321495493),(-8159090380113836,-6799241983428197),(4305441243766194,4843621399236968)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 3, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR11 : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,12240474660114586),(-16318180760227671,-10878787173485114),(12916323731298582,17066921131812614),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨19580235962074880,[12, 9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨52477358075853056,[9, 2, 1, 4, 12]⟩,.terminal⟩] (.branch (2,1) (.branch (0,3) (.branch (2,0) .done .done) .done) .done)
def boxR12 : Box := [(0,2358079250676146),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(9019057052415873,9687242798473936),(-17678029156913310,-16998104958570491),(15069044353181679,15850479416909453),(-2719696793371279,-858911388837353),(2152720621883097,3134651617565763)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨16476176834851840,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨38592988360447744,[2, 1, 4, 5]⟩,.terminal⟩,⟨⟨6041228500700672,[2, 1, 4, 5, 6]⟩,.terminal⟩,⟨⟨10947200341927680,[2, 7, 1, 5, 6]⟩,.terminal⟩] .done
def boxR13 : Box := [(0,2358079250676146),(314803579965265592,318340698841279812),(0,7074237752028440),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-17678029156913310,-16998104958570491),(13408207603175928,15069044353181679),(-2719696793371279,0),(4305441243766194,6432984221716499)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨10940497369081088,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨41490512624868096,[2, 1, 11, 4, 5]⟩,.terminal⟩,⟨⟨19626584043978752,[2, 7, 1, 11, 5]⟩,.terminal⟩] .done
def boxR14 : Box := [(0,589519812669036),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-17678029156913310,-17508048107327606),(8610882487532388,9687242798473936),(-16488161809813376,-16318180760227671),(14007152486547006,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,3938604679430388)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 4, 5, 6, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def boxR15 : Box := [(4716158501352293,7074237752028440),(311266461089251372,314803579965265592),(0,3537118876014220),(-19037877553598949,-18977724954959996),(10779425515914333,10811906197002871),(-16373628358263916,-16318180760227671),(15023461439769226,15069044353181679),(-3800553858468764,-3107374935918644),(4249110940202984,4305441243766194)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨6270838504812032,[5, 6, 0, 2, 7, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28878745662788864,[6, 0, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36908009870327040,[6, 0, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02L,boxR02L),(ruleR02RLL,boxR02RLL),(ruleR02RLRLLLLL,boxR02RLRLLLLL),(ruleR02RLRLLLLR,boxR02RLRLLLLR),(ruleR02RLRLLLRLL,boxR02RLRLLLRLL),(ruleR02RLRLLLRLR,boxR02RLRLLLRLR),(ruleR02RLRLLLRR,boxR02RLRLLLRR),(ruleR02RLRLLR,boxR02RLRLLR),(ruleR02RLRLR,boxR02RLRLR),(ruleR02RLRR,boxR02RLRR),(ruleR02RR,boxR02RR),(ruleR03L,boxR03L),(ruleR03RLL,boxR03RLL),(ruleR03RLRL,boxR03RLRL),(ruleR03RLRR,boxR03RLRR),(ruleR03RR,boxR03RR),(ruleR04,boxR04),(ruleR05L,boxR05L),(ruleR05R,boxR05R),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((527,682,0,0),boxR00),((527,966,1,0),boxR01),((527,971,1,0),boxR02),((527,976,0,0),boxR03),((527,1236,4,0),boxR04),((527,1333,1,0),boxR05),((527,1384,1,0),boxR06),((527,1439,0,0),boxR07),((527,1439,8,0),boxR08),((527,1439,10,0),boxR09),((527,1644,0,0),boxR10),((527,1748,1,0),boxR11),((527,2111,3,0),boxR12),((527,2111,8,0),boxR13),((527,2168,1,0),boxR14),((527,2179,0,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 527 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 527 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (527,682,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (527,966,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit
theorem geometryR02RLRLLLLL : EfficientHigh.check ruleR02RLRLLLLL boxR02RLRLLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02RLRLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLLLL boxR02RLRLLLLL).symm.trans geometryR02RLRLLLLL) hit
theorem geometryR02RLRLLLLR : EfficientHigh.check ruleR02RLRLLLLR boxR02RLRLLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02RLRLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLLLR boxR02RLRLLLLR).symm.trans geometryR02RLRLLLLR) hit
theorem areaR02RLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLLLL 4 hit with left | right
  · exact areaR02RLRLLLLL p w left
  · exact areaR02RLRLLLLR p w right
theorem geometryR02RLRLLLRLL : EfficientHigh.check ruleR02RLRLLLRLL boxR02RLRLLLRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02RLRLLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLLRLL boxR02RLRLLLRLL).symm.trans geometryR02RLRLLLRLL) hit
theorem geometryR02RLRLLLRLR : EfficientHigh.check ruleR02RLRLLLRLR boxR02RLRLLLRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02RLRLLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLLRLR boxR02RLRLLLRLR).symm.trans geometryR02RLRLLLRLR) hit
theorem areaR02RLRLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLLLRL 6 hit with left | right
  · exact areaR02RLRLLLRLL p w left
  · exact areaR02RLRLLLRLR p w right
theorem geometryR02RLRLLLRR : EfficientHigh.check ruleR02RLRLLLRR boxR02RLRLLLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02RLRLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLLRR boxR02RLRLLLRR).symm.trans geometryR02RLRLLLRR) hit
theorem areaR02RLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLLLR 4 hit with left | right
  · exact areaR02RLRLLLRL p w left
  · exact areaR02RLRLLLRR p w right
theorem areaR02RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLLL 5 hit with left | right
  · exact areaR02RLRLLLL p w left
  · exact areaR02RLRLLLR p w right
theorem geometryR02RLRLLR : EfficientHigh.check ruleR02RLRLLR boxR02RLRLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLR boxR02RLRLLR).symm.trans geometryR02RLRLLR) hit
theorem areaR02RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLL 8 hit with left | right
  · exact areaR02RLRLLL p w left
  · exact areaR02RLRLLR p w right
theorem geometryR02RLRLR : EfficientHigh.check ruleR02RLRLR boxR02RLRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLR boxR02RLRLR).symm.trans geometryR02RLRLR) hit
theorem areaR02RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRL 5 hit with left | right
  · exact areaR02RLRLL p w left
  · exact areaR02RLRLR p w right
theorem geometryR02RLRR : EfficientHigh.check ruleR02RLRR boxR02RLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR02RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRR boxR02RLRR).symm.trans geometryR02RLRR) hit
theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLR 3 hit with left | right
  · exact areaR02RLRL p w left
  · exact areaR02RLRR p w right
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 7 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (527,971,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit
theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit
theorem geometryR03RLRL : EfficientHigh.check ruleR03RLRL boxR03RLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR03RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRL boxR03RLRL).symm.trans geometryR03RLRL) hit
theorem geometryR03RLRR : EfficientHigh.check ruleR03RLRR boxR03RLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR03RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRR boxR03RLRR).symm.trans geometryR03RLRR) hit
theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLR 3 hit with left | right
  · exact areaR03RLRL p w left
  · exact areaR03RLRR p w right
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 7 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right
theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (527,976,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (527,1236,4,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : stationaryView.lookup (527,1333,1,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (527,1384,1,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (527,1439,0,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (527,1439,8,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (527,1439,10,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (527,1644,0,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (527,1748,1,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (527,2111,3,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (527,2111,8,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 29 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (527,2168,1,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 30 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (527,2179,0,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0527B002
