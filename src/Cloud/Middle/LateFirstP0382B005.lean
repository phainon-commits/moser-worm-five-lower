import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0382B005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(0,7074237752028440),(2389090427029771,5439393586742556),(12916323731298582,14374860227194732),(0,3225309438352701),(12916323731298582,14699205869478253),(0,2719696793371278),(0,4305441243766194)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(2389090427029771,5439393586742556),(12916323731298582,14374860227194732),(0,3225309438352701),(12916323731298582,14699205869478253),(0,2719696793371278),(0,4305441243766194)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done
def boxR02 : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(0,7074237752028440),(2925333674372806,5439393586742556),(12916323731298582,14292291591914492),(0,2778034981792355),(12916323731298582,14348721334957474),(0,2719696793371278),(0,4305441243766194)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2925333674372806,5439393586742556),(12916323731298582,14292291591914492),(0,2778034981792355),(12916323731298582,14348721334957474),(0,2719696793371278),(0,4305441243766194)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(3021971554888952,5439393586742556),(12916323731298582,14370149822272473),(0,2701313099692352),(12916323731298582,14416843143209050),(0,2719696793371278),(0,4305441243766194)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR05 : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(3021971554888952,5439393586742556),(12916323731298582,14370149822272473),(0,2701313099692352),(12916323731298582,14416843143209050),(0,2719696793371278),(0,4305441243766194)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done
def boxR06 : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(2583586123129125,5439393586742556),(12916323731298582,14622816893462706),(0,2963596256806947),(12916323731298582,14877327197908429),(0,2719696793371278),(0,4305441243766194)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR07 : Box := [(9432317002704587,9727076909039105),(132641957850533254,134410517288540364),(10611356628042660,10832426557793548),(15638256561884849,16318180760227669),(7534522176590839,8298186396476979),(8159090380113834,9518938776799473),(8105317040275061,8610882487532388),(0,339962099171409),(1076360310941548,1614540466412322)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done
def boxR08 : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,13091256511192580),(13992684042240130,15054985196008940),(2858275436209229,5439393586742556),(12916323731298582,14910665364366016),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR09 : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,8357159052013560),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done
def boxR10 : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def boxR10L : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def boxR10LL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def boxR10LLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,11495636347046215),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def boxR10LLLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,11495636347046215),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR10LLLL : FullHigh.Rule := .corner [⟨⟨62272618111038208,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨1428090434146304,[4, 0, 9, 2, 3, 1, 11]⟩,.terminal⟩,⟨⟨8356885492743424,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR10LLLR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(10611356628042660,11495636347046215),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR10LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR10LLR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(11495636347046215,12379916066049770),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨62272618111038208,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨1428090434146304,[4, 0, 9, 2, 3, 1, 11]⟩,.terminal⟩,⟨⟨8356885492743424,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR10LR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR10LR : FullHigh.Rule := .corner [⟨⟨62272618111038208,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨1428090434146304,[4, 0, 9, 2, 3, 1, 11]⟩,.terminal⟩,⟨⟨8356885492743424,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR10R : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(12379916066049770,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR10R : FullHigh.Rule := .corner [⟨⟨62272618111038208,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨1428090434146304,[4, 0, 9, 2, 3, 1, 11]⟩,.terminal⟩,⟨⟨8356885492743424,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR11 : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def boxR11L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def boxR11LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def boxR11LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,11495636347046215),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def boxR11LLLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,11495636347046215),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR11LLLL : FullHigh.Rule := .corner [⟨⟨62272618111038208,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨1428090434146304,[4, 0, 9, 2, 3, 1, 11]⟩,.terminal⟩,⟨⟨8356885492743424,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR11LLLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,11495636347046215),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR11LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done
def boxR11LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(11495636347046215,12379916066049770),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨62272618111038208,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨1428090434146304,[4, 0, 9, 2, 3, 1, 11]⟩,.terminal⟩,⟨⟨8356885492743424,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR11LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR11LR : FullHigh.Rule := .corner [⟨⟨62272618111038208,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨1428090434146304,[4, 0, 9, 2, 3, 1, 11]⟩,.terminal⟩,⟨⟨8356885492743424,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR11R : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(12379916066049770,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR11R : FullHigh.Rule := .corner [⟨⟨62272618111038208,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨1428090434146304,[4, 0, 9, 2, 3, 1, 11]⟩,.terminal⟩,⟨⟨8356885492743424,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR12 : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def boxR12L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def boxR12LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def boxR12LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,11495636347046215),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def boxR12LLLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,11495636347046215),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR12LLLL : FullHigh.Rule := .corner [⟨⟨62272618111038208,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨1428090434146304,[4, 0, 9, 2, 3, 1, 11]⟩,.terminal⟩,⟨⟨8356885492743424,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR12LLLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(10611356628042660,11495636347046215),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR12LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR12LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(11495636347046215,12379916066049770),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨62272618111038208,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨1428090434146304,[4, 0, 9, 2, 3, 1, 11]⟩,.terminal⟩,⟨⟨8356885492743424,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR12LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR12LR : FullHigh.Rule := .corner [⟨⟨62272618111038208,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨1428090434146304,[4, 0, 9, 2, 3, 1, 11]⟩,.terminal⟩,⟨⟨8356885492743424,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR12R : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(12379916066049770,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR12R : FullHigh.Rule := .corner [⟨⟨62272618111038208,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨1428090434146304,[4, 0, 9, 2, 3, 1, 11]⟩,.terminal⟩,⟨⟨8356885492743424,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR13 : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨46652020873095424,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨10081664567545856,[1, 11, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨15323908597286656,[11, 4, 7, 0, 9, 2, 3, 1]⟩,.terminal⟩] (.branch (2,3) .done .done)
def boxR14 : Box := [(9432317002704587,10611356628042660),(120262041784483484,123799160660497704),(10611356628042660,11495636347046215),(10878787173485113,12238635570170752),(11839963420357033,12916323731298582),(6799241983428195,8159090380113834),(10763603109415485,12916323731298582),(0,679924198342819),(3229080932824645,4305441243766194)]
def boxR14L : Box := [(9432317002704587,10611356628042660),(120262041784483484,123799160660497704),(10611356628042660,11495636347046215),(10878787173485113,12238635570170752),(11839963420357033,12916323731298582),(6799241983428195,8159090380113834),(10763603109415485,12916323731298582),(0,339962099171409),(3229080932824645,4305441243766194)]
def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7, 12]⟩,(.rotate 2 .terminal)⟩] .done
def boxR14R : Box := [(9432317002704587,10611356628042660),(120262041784483484,123799160660497704),(10611356628042660,11495636347046215),(10878787173485113,12238635570170752),(11839963420357033,12916323731298582),(6799241983428195,8159090380113834),(10763603109415485,12916323731298582),(339962099171409,679924198342819),(3229080932824645,4305441243766194)]
def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩] .done
def boxR15 : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(10611356628042660,12379916066049770),(10878787173485113,12238635570170752),(11839963420357033,12459790594480304),(8159090380113834,10329166433808938),(11171121950193225,12916323731298582),(0,1359848396685639),(3527609059740317,4305441243766194)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10LLLL,boxR10LLLL),(ruleR10LLLR,boxR10LLLR),(ruleR10LLR,boxR10LLR),(ruleR10LR,boxR10LR),(ruleR10R,boxR10R),(ruleR11LLLL,boxR11LLLL),(ruleR11LLLR,boxR11LLLR),(ruleR11LLR,boxR11LLR),(ruleR11LR,boxR11LR),(ruleR11R,boxR11R),(ruleR12LLLL,boxR12LLLL),(ruleR12LLLR,boxR12LLLR),(ruleR12LLR,boxR12LLR),(ruleR12LR,boxR12LR),(ruleR12R,boxR12R),(ruleR13,boxR13),(ruleR14L,boxR14L),(ruleR14R,boxR14R),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((382,8065,4,0),boxR00),((382,8065,5,0),boxR01),((382,8065,6,0),boxR02),((382,8065,7,0),boxR03),((382,8065,16,0),boxR04),((382,8065,17,0),boxR05),((382,8065,18,0),boxR06),((382,8407,0,0),boxR07),((382,9143,4,0),boxR08),((382,9518,1,0),boxR09),((382,9518,7,0),boxR10),((382,9518,8,0),boxR11),((382,9518,11,0),boxR12),((382,9519,5,0),boxR13),((382,9607,0,0),boxR14),((382,9607,4,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 382 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 382 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (382,8065,4,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (382,8065,5,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (382,8065,6,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (382,8065,7,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (382,8065,16,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (382,8065,17,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (382,8065,18,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (382,8407,0,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (382,9143,4,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (382,9518,1,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10LLLL : EfficientHigh.check ruleR10LLLL boxR10LLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR10LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLLL boxR10LLLL).symm.trans geometryR10LLLL) hit
theorem geometryR10LLLR : EfficientHigh.check ruleR10LLLR boxR10LLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR10LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLLR boxR10LLLR).symm.trans geometryR10LLLR) hit
theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLL 4 hit with left | right
  · exact areaR10LLLL p w left
  · exact areaR10LLLR p w right
theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit
theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right
theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit
theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 0 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right
theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right
theorem source_R10 : stationaryView.lookup (382,9518,7,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11LLLL : EfficientHigh.check ruleR11LLLL boxR11LLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR11LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLLL boxR11LLLL).symm.trans geometryR11LLLL) hit
theorem geometryR11LLLR : EfficientHigh.check ruleR11LLLR boxR11LLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR11LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLLR boxR11LLLR).symm.trans geometryR11LLLR) hit
theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LLL 4 hit with left | right
  · exact areaR11LLLL p w left
  · exact areaR11LLLR p w right
theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit
theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right
theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit
theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 0 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right
theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right
theorem source_R11 : stationaryView.lookup (382,9518,8,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12LLLL : EfficientHigh.check ruleR12LLLL boxR12LLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR12LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLLL boxR12LLLL).symm.trans geometryR12LLLL) hit
theorem geometryR12LLLR : EfficientHigh.check ruleR12LLLR boxR12LLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR12LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLLR boxR12LLLR).symm.trans geometryR12LLLR) hit
theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLL 4 hit with left | right
  · exact areaR12LLLL p w left
  · exact areaR12LLLR p w right
theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit
theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right
theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit
theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 0 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right
theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right
theorem source_R12 : stationaryView.lookup (382,9518,11,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (382,9519,5,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit
theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right
theorem source_R14 : stationaryView.lookup (382,9607,0,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (382,9607,4,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0382B005
