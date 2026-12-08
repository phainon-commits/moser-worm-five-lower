import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B059
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-627127328975252)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩] .done
def boxR01 : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-59128299939702)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done
def boxR02 : Box := [(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-137942734570566)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done
def boxR03 : Box := [(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-8072702332061615,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def boxR03L : Box := [(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-8072702332061615,-7803612254326228),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR03R : Box := [(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-7803612254326228,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def boxR03RL : Box := [(68384298269608258,70742377520284405),(342216251254375798,342658391113877575),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-7803612254326228,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR03RR : Box := [(68384298269608258,70742377520284405),(342658391113877575,343100530973379353),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-7803612254326228,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def boxR03RRL : Box := [(68384298269608258,70742377520284405),(342658391113877575,343100530973379353),(0,3537118876014220),(-4079545190056918,-3399620991714099),(-7803612254326228,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def boxR03RRLL : Box := [(68384298269608258,70742377520284405),(342658391113877575,343100530973379353),(0,3537118876014220),(-4079545190056918,-3399620991714099),(-7803612254326228,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def ruleR03RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done
def boxR03RRLR : Box := [(68384298269608258,70742377520284405),(342658391113877575,343100530973379353),(0,3537118876014220),(-4079545190056918,-3399620991714099),(-7803612254326228,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]
def boxR03RRLRL : Box := [(68384298269608258,70742377520284405),(342658391113877575,343100530973379353),(0,3537118876014220),(-4079545190056918,-3399620991714099),(-7803612254326228,-7669067215458535),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]
def ruleR03RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR03RRLRR : Box := [(68384298269608258,70742377520284405),(342658391113877575,343100530973379353),(0,3537118876014220),(-4079545190056918,-3399620991714099),(-7669067215458535,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]
def ruleR03RRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,3) .done (.branch (2,1) .done (.branch (2,3) .done .done))))
def boxR03RRR : Box := [(68384298269608258,70742377520284405),(342658391113877575,343100530973379353),(0,3537118876014220),(-3399620991714099,-2719696793371279),(-7803612254326228,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]
def boxR03RRRL : Box := [(68384298269608258,70742377520284405),(342658391113877575,343100530973379353),(0,3537118876014220),(-3399620991714099,-2719696793371279),(-7803612254326228,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]
def ruleR03RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done
def boxR03RRRR : Box := [(68384298269608258,70742377520284405),(342658391113877575,343100530973379353),(0,3537118876014220),(-3399620991714099,-2719696793371279),(-7803612254326228,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]
def boxR03RRRRL : Box := [(68384298269608258,70742377520284405),(342658391113877575,343100530973379353),(0,3537118876014220),(-3399620991714099,-2719696793371279),(-7803612254326228,-7669067215458535),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]
def ruleR03RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR03RRRRR : Box := [(68384298269608258,70742377520284405),(342658391113877575,343100530973379353),(0,3537118876014220),(-3399620991714099,-2719696793371279),(-7669067215458535,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]
def boxR03RRRRRL : Box := [(68384298269608258,70742377520284405),(342658391113877575,342879461043628464),(0,3537118876014220),(-3399620991714099,-2719696793371279),(-7669067215458535,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]
def ruleR03RRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR03RRRRRR : Box := [(68384298269608258,70742377520284405),(342879461043628464,343100530973379353),(0,3537118876014220),(-3399620991714099,-2719696793371279),(-7669067215458535,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]
def boxR03RRRRRRL : Box := [(68384298269608258,70742377520284405),(342879461043628464,343100530973379353),(0,3537118876014220),(-3399620991714099,-3059658892542689),(-7669067215458535,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]
def boxR03RRRRRRLL : Box := [(68384298269608258,70742377520284405),(342879461043628464,343100530973379353),(0,1768559438007110),(-3399620991714099,-3059658892542689),(-7669067215458535,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]
def ruleR03RRRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done
def boxR03RRRRRRLR : Box := [(68384298269608258,70742377520284405),(342879461043628464,343100530973379353),(1768559438007110,3537118876014220),(-3399620991714099,-3059658892542689),(-7669067215458535,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]
def ruleR03RRRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR03RRRRRRR : Box := [(68384298269608258,70742377520284405),(342879461043628464,343100530973379353),(0,3537118876014220),(-3059658892542689,-2719696793371279),(-7669067215458535,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]
def ruleR03RRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩] (.branch (2,1) .done .done)
def boxR04 : Box := [(68973818082277294,69563337894946331),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8072702332061615,-7803612254326228),(-6799241983428197,-5439393586742557),(-9418152720738551,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]
def boxR04L : Box := [(68973818082277294,69563337894946331),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8072702332061615,-7803612254326228),(-6799241983428197,-5439393586742557),(-9418152720738551,-9283607681870858),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR04R : Box := [(68973818082277294,69563337894946331),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8072702332061615,-7803612254326228),(-6799241983428197,-5439393586742557),(-9283607681870858,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]
def boxR04RL : Box := [(68973818082277294,69563337894946331),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8072702332061615,-7938157293193922),(-6799241983428197,-5439393586742557),(-9283607681870858,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]
def ruleR04RL : FullHigh.Rule := .corner [⟨⟨33087542196612864,[6, 2, 7, 1, 11, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨38970051841315072,[6, 2, 7, 1, 8, 4, 12, 0]⟩,.terminal⟩] .done
def boxR04RR : Box := [(68973818082277294,69563337894946331),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7938157293193922,-7803612254326228),(-6799241983428197,-5439393586742557),(-9283607681870858,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]
def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR05 : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-8610882487532389,-7534522176590841),(-6119317785085377,-5779355685913967),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨21373318318240000,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨22321135198462720,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨28363140521225216,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done
def boxR06 : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 8, 5, 4, 0, 6, 2]⟩,.terminal⟩] .done
def boxR07 : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 8, 5, 4, 0, 6, 2]⟩,.terminal⟩] .done
def boxR08 : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 8, 5, 4, 0, 6, 2]⟩,.terminal⟩] .done
def boxR09 : Box := [(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 8, 5, 4, 0, 6, 2]⟩,.terminal⟩] .done
def boxR10 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨29088280419570432,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨7721649230787584,[6, 2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨7702705534443520,[6, 2, 7, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨27544958853126400,[4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR11 : Box := [(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done
def boxR12 : Box := [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(6189958033024885,7074237752028440),(-8159090380113836,-6799241983428197),(-8610882487532389,-8072702332061615),(-10878787173485114,-9518938776799475),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1142233201683201)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 12]⟩,.terminal⟩] .done
def boxR13 : Box := [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(5305678314021330,6189958033024885),(-8159090380113836,-7356981632368610),(-8366068252940409,-8072702332061615),(-10628729307774994,-9518938776799475),(-10225422953944712,-9687242798473938),(-5330792704464234,-4079545190056918),(-2152720621883098,-1461106069699541)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨48933134446835200,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 9 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1683818510731264,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1638601108633344,[6, 2, 7, 1, 3, 12, 0]⟩,.terminal⟩,⟨⟨10104828440710400,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨4283526600550656,[6, 2, 7, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨2521208028588544,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨2892476901878528,[11, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 6 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR14 : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-8159090380113836,-5439393586742557),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩] .done
def boxR15 : Box := [(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-8159090380113836,-5439393586742557),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03L,boxR03L),(ruleR03RL,boxR03RL),(ruleR03RRLL,boxR03RRLL),(ruleR03RRLRL,boxR03RRLRL),(ruleR03RRLRR,boxR03RRLRR),(ruleR03RRRL,boxR03RRRL),(ruleR03RRRRL,boxR03RRRRL),(ruleR03RRRRRL,boxR03RRRRRL),(ruleR03RRRRRRLL,boxR03RRRRRRLL),(ruleR03RRRRRRLR,boxR03RRRRRRLR),(ruleR03RRRRRRR,boxR03RRRRRRR),(ruleR04L,boxR04L),(ruleR04RL,boxR04RL),(ruleR04RR,boxR04RR),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((768,35378,29,0),boxR00),((768,35378,32,0),boxR01),((768,35378,33,0),boxR02),((768,35407,0,0),boxR03),((768,35412,0,0),boxR04),((768,35431,2,0),boxR05),((768,35467,20,0),boxR06),((768,35467,21,0),boxR07),((768,35467,24,0),boxR08),((768,35467,25,0),boxR09),((768,35478,2,0),boxR10),((768,35478,3,0),boxR11),((768,35540,0,0),boxR12),((768,35540,3,0),boxR13),((768,35543,4,0),boxR14),((768,35543,5,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 768 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (768,35378,29,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (768,35378,32,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (768,35378,33,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit
theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit
theorem geometryR03RRLL : EfficientHigh.check ruleR03RRLL boxR03RRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR03RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLL boxR03RRLL).symm.trans geometryR03RRLL) hit
theorem geometryR03RRLRL : EfficientHigh.check ruleR03RRLRL boxR03RRLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR03RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLRL boxR03RRLRL).symm.trans geometryR03RRLRL) hit
theorem geometryR03RRLRR : EfficientHigh.check ruleR03RRLRR boxR03RRLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRLRR boxR03RRLRR).symm.trans geometryR03RRLRR) hit
theorem areaR03RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRLR 4 hit with left | right
  · exact areaR03RRLRL p w left
  · exact areaR03RRLRR p w right
theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRL 8 hit with left | right
  · exact areaR03RRLL p w left
  · exact areaR03RRLR p w right
theorem geometryR03RRRL : EfficientHigh.check ruleR03RRRL boxR03RRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRL boxR03RRRL).symm.trans geometryR03RRRL) hit
theorem geometryR03RRRRL : EfficientHigh.check ruleR03RRRRL boxR03RRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRL boxR03RRRRL).symm.trans geometryR03RRRRL) hit
theorem geometryR03RRRRRL : EfficientHigh.check ruleR03RRRRRL boxR03RRRRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRRL boxR03RRRRRL).symm.trans geometryR03RRRRRL) hit
theorem geometryR03RRRRRRLL : EfficientHigh.check ruleR03RRRRRRLL boxR03RRRRRRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03RRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRRRLL boxR03RRRRRRLL).symm.trans geometryR03RRRRRRLL) hit
theorem geometryR03RRRRRRLR : EfficientHigh.check ruleR03RRRRRRLR boxR03RRRRRRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03RRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRRRLR boxR03RRRRRRLR).symm.trans geometryR03RRRRRRLR) hit
theorem areaR03RRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRRRL 2 hit with left | right
  · exact areaR03RRRRRRLL p w left
  · exact areaR03RRRRRRLR p w right
theorem geometryR03RRRRRRR : EfficientHigh.check ruleR03RRRRRRR boxR03RRRRRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR03RRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRRRRR boxR03RRRRRRR).symm.trans geometryR03RRRRRRR) hit
theorem areaR03RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRRR 3 hit with left | right
  · exact areaR03RRRRRRL p w left
  · exact areaR03RRRRRRR p w right
theorem areaR03RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRRR 1 hit with left | right
  · exact areaR03RRRRRL p w left
  · exact areaR03RRRRRR p w right
theorem areaR03RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRR 4 hit with left | right
  · exact areaR03RRRRL p w left
  · exact areaR03RRRRR p w right
theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRR 8 hit with left | right
  · exact areaR03RRRL p w left
  · exact areaR03RRRR p w right
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 3 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (768,35407,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit
theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit
theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (768,35412,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (768,35431,2,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (768,35467,20,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (768,35467,21,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (768,35467,24,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (768,35467,25,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (768,35478,2,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (768,35478,3,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (768,35540,0,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (768,35540,3,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (768,35543,4,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (768,35543,5,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0768B059
