import CropRoute
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.P382L14794S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,9,5,3,11,6,4,0] [0],.corner [1,72057594037927936,6,0,9,5,3,6,4,1,4,0] [0],.land 382 14794 2 0,.corner [1,72057594037927936,6,0,9,5,3,6,4,0] [0]],[0,1,2,-9,5292175598667427,-7,9572696444111544,3,-5,9515405612819810]⟩
def localLedger : Ledger := fun key => if key = (382,14794,2,0) then some [(0,2358079250676146),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,9515405612819810),(16318180760227669,19037877553598947),(9572696444111544,10763603109415485),(1359848396685639,2719696793371278),(5292175598667427,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P382L14794S2O0
namespace FifthStrict.CloudRoute.Crop.P382L14804S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,19454153818078210),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]
def packet : CropRoute.Packet := ⟨#[.land 382 14804 0 0,.corner [1,72057594037927936,6,0,9,3,11,4,7,0] [0]],[0,1,-7,12464253121279073]⟩
def localLedger : Ledger := fun key => if key = (382,14804,0,0) then some [(0,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,19454153818078210),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12464253121279073),(0,2719696793371278),(4305441243766194,5381801554707742)] else (none)
end FifthStrict.CloudRoute.Crop.P382L14804S0O0
namespace FifthStrict.CloudRoute.Crop.P382L15118S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(2358079250676146,2947599063345182),(120262041784483484,123799160660497704),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(5381801554707742,5919981710178516)]
def packet : CropRoute.Packet := ⟨#[.corner [2,67948640224222464,8,11,4,12,0,9,2,1,3,0,4108953813705472,7,4,0,9,2,1,3,11,0] [0],.land 382 15118 1 0,.corner [1,72057594037927936,9,0,9,2,1,3,11,6,4,7,1,8,0] [0]],[0,1,2,-7,12621937474888211,-5,9141596755684892]⟩
def localLedger : Ledger := fun key => if key = (382,15118,1,0) then some [(2358079250676146,2947599063345182),(120262041784483484,123799160660497704),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(9141596755684892,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12621937474888211),(2719696793371278,4079545190056917),(5381801554707742,5919981710178516)] else (none)
end FifthStrict.CloudRoute.Crop.P382L15118S1O0
namespace FifthStrict.CloudRoute.Crop.P382L15187S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,9,5,3,6,4,2,1,4,1,1,5,1,0,0] [0],.land 382 15187 1 0,.corner [3,67558582254249472,7,11,4,12,0,9,1,3,2,0,3,1,1,4,1,0,0,3727499247868160,6,4,0,9,1,3,11,2,0,3,1,1,0,1,0,0,771512535810304,5,0,1,3,11,4,0] [0]],[0,1,-7,9947950056006921,2,-5,12714390970918575]⟩
def localLedger : Ledger := fun key => if key = (382,15187,1,0) then some [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,12714390970918575),(16318180760227669,21757574346970226),(9947950056006921,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P382L15187S1O0
namespace FifthStrict.CloudRoute.Crop.P382L15187S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 382 15187 2 0,.corner [3,67558582254249472,7,11,4,12,0,9,1,3,2,0,3,1,1,4,1,0,0,3727499247868160,6,4,0,9,1,3,11,2,0,3,1,1,0,1,0,0,771512535810304,5,0,1,3,11,4,0] [0]],[0,1,-5,12811288979349197]⟩
def localLedger : Ledger := fun key => if key = (382,15187,2,0) then some [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,12811288979349197),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P382L15187S2O0
namespace FifthStrict.CloudRoute.Crop.P382L15187S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,8,5,1,3,11,4,2,2,6,1,1,5,1,0,0] [0],.land 382 15187 3 0,.corner [3,67558582254249472,7,11,4,12,0,9,1,3,2,0,3,1,1,4,1,0,0,3727499247868160,6,4,0,9,1,3,11,2,0,3,1,1,0,1,0,0,771512535810304,5,0,1,3,11,4,0] [0]],[0,1,-7,8857966536336562,2,-5,12811288979349197]⟩
def localLedger : Ledger := fun key => if key = (382,15187,3,0) then some [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,12811288979349197),(10878787173485113,16318180760227669),(8857966536336562,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P382L15187S3O0
namespace FifthStrict.CloudRoute.Crop.P382L15187S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 382 15187 4 0,.corner [1,72057594037927936,8,0,9,1,3,11,6,4,7,2,0,4,1,1,9,1,0,0] [0],.corner [3,67558582254249472,7,11,4,12,0,9,1,3,2,0,3,1,1,4,1,0,0,3727499247868160,6,4,0,9,1,3,11,2,0,3,1,1,0,1,0,0,771512535810304,5,0,1,3,11,4,0] [0]],[0,1,-7,16663166579747416,2,-5,12811288979349197]⟩
def localLedger : Ledger := fun key => if key = (382,15187,4,0) then some [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,12811288979349197),(10878787173485113,16318180760227669),(12916323731298582,16663166579747416),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P382L15187S4O0
namespace FifthStrict.CloudRoute.Crop.P382L15187S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,9,8,5,3,11,6,4,2,1,5,1,1,8,1,0,0] [0],.land 382 15187 5 0,.corner [3,67558582254249472,7,11,4,12,0,9,1,3,2,0,3,1,1,4,1,0,0,3727499247868160,6,4,0,9,1,3,11,2,0,3,1,1,0,1,0,0,771512535810304,5,0,1,3,11,4,0] [0]],[0,1,-7,9440462112140662,2,-5,12811288979349197]⟩
def localLedger : Ledger := fun key => if key = (382,15187,5,0) then some [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,12811288979349197),(16318180760227669,21757574346970226),(9440462112140662,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P382L15187S5O0
namespace FifthStrict.CloudRoute.Crop.P382L15187S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 382 15187 6 0,.corner [1,72057594037927936,7,0,9,1,3,6,4,7,1,4,0] [0],.corner [1,72057594037927936,7,0,9,1,3,5,6,4,2,1,5,1,1,1,1,0,0] [0],.corner [3,67558582254249472,7,11,4,12,0,9,1,3,2,0,3,1,1,4,1,0,0,3727499247868160,6,4,0,9,1,3,11,2,0,3,1,1,0,1,0,0,771512535810304,5,0,1,3,11,4,0] [0]],[0,1,-7,16050081114122335,2,-6,21506537218557132,3,-5,12633522174281689]⟩
def localLedger : Ledger := fun key => if key = (382,15187,6,0) then some [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,12633522174281689),(16318180760227669,21506537218557132),(12916323731298582,16050081114122335),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P382L15187S6O0
namespace FifthStrict.CloudRoute.Crop.P382L15187S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]
def packet : CropRoute.Packet := ⟨#[.land 382 15187 7 0,.corner [1,72057594037927936,8,0,9,1,3,5,6,4,7,2,0,4,1,1,9,1,0,0] [0],.corner [3,67558582254249472,7,11,4,12,0,9,1,3,2,0,3,1,1,4,1,0,0,3727499247868160,6,4,0,9,1,3,11,2,0,3,1,1,0,1,0,0,771512535810304,5,0,1,3,11,4,0] [0]],[0,1,-7,17178798472891842,2,-5,12811288979349197]⟩
def localLedger : Ledger := fun key => if key = (382,15187,7,0) then some [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,12811288979349197),(16318180760227669,21757574346970226),(12916323731298582,17178798472891842),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)] else (none)
end FifthStrict.CloudRoute.Crop.P382L15187S7O0
namespace FifthStrict.CloudRoute.Crop.P382L15257S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,7,0,5,3,11,6,4,12,1,1,0] [0],.land 382 15257 1 0],[0,1,-7,8614648217396810]⟩
def localLedger : Ledger := fun key => if key = (382,15257,1,0) then some [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8614648217396810,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P382L15257S1O0
namespace FifthStrict.CloudRoute.Crop.P382L15257S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,5,3,6,4,12,1,1,0] [0],.land 382 15257 2 0],[0,1,-7,9584282584656903]⟩
def localLedger : Ledger := fun key => if key = (382,15257,2,0) then some [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(9584282584656903,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P382L15257S2O0
namespace FifthStrict.CloudRoute.Crop.P382L15257S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,6,0,8,3,11,4,12,1,1,0] [0],.land 382 15257 6 0],[0,1,-7,9900105975293558]⟩
def localLedger : Ledger := fun key => if key = (382,15257,6,0) then some [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(9900105975293558,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P382L15257S6O0
namespace FifthStrict.CloudRoute.Crop.P382L15257S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.land 382 15257 7 0,.corner [1,72057594037927936,8,0,2,3,11,6,4,7,12,2,2,6,1,1,11,1,0,0] [0]],[0,1,-7,16174034587386378]⟩
def localLedger : Ledger := fun key => if key = (382,15257,7,0) then some [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,16174034587386378),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P382L15257S7O0
namespace FifthStrict.CloudRoute.Crop.P382L15257S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,8,5,3,11,6,4,12,2,0,4,1,1,8,1,0,0] [0],.land 382 15257 8 0],[0,1,-7,8651881096812148]⟩
def localLedger : Ledger := fun key => if key = (382,15257,8,0) then some [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8651881096812148,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P382L15257S8O0
namespace FifthStrict.CloudRoute.Crop.P382L15257S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def box : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]
def packet : CropRoute.Packet := ⟨#[.corner [1,72057594037927936,8,0,8,5,3,11,6,4,12,2,0,4,1,1,8,1,0,0] [0],.land 382 15257 9 0],[0,1,-7,9458152972052914]⟩
def localLedger : Ledger := fun key => if key = (382,15257,9,0) then some [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(9458152972052914,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)] else (none)
end FifthStrict.CloudRoute.Crop.P382L15257S9O0
namespace FifthStrict.CloudRoute.Crop
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def batchRows_Part0382Block0030 : List (Ledger × CropRoute.Packet × Box) := [(P382L14794S2O0.localLedger,P382L14794S2O0.packet,P382L14794S2O0.box),(P382L14804S0O0.localLedger,P382L14804S0O0.packet,P382L14804S0O0.box),(P382L15118S1O0.localLedger,P382L15118S1O0.packet,P382L15118S1O0.box),(P382L15187S1O0.localLedger,P382L15187S1O0.packet,P382L15187S1O0.box),(P382L15187S2O0.localLedger,P382L15187S2O0.packet,P382L15187S2O0.box),(P382L15187S3O0.localLedger,P382L15187S3O0.packet,P382L15187S3O0.box),(P382L15187S4O0.localLedger,P382L15187S4O0.packet,P382L15187S4O0.box),(P382L15187S5O0.localLedger,P382L15187S5O0.packet,P382L15187S5O0.box),(P382L15187S6O0.localLedger,P382L15187S6O0.packet,P382L15187S6O0.box),(P382L15187S7O0.localLedger,P382L15187S7O0.packet,P382L15187S7O0.box),(P382L15257S1O0.localLedger,P382L15257S1O0.packet,P382L15257S1O0.box),(P382L15257S2O0.localLedger,P382L15257S2O0.packet,P382L15257S2O0.box),(P382L15257S6O0.localLedger,P382L15257S6O0.packet,P382L15257S6O0.box),(P382L15257S7O0.localLedger,P382L15257S7O0.packet,P382L15257S7O0.box),(P382L15257S8O0.localLedger,P382L15257S8O0.packet,P382L15257S8O0.box),(P382L15257S9O0.localLedger,P382L15257S9O0.packet,P382L15257S9O0.box)]
private theorem batchOK_Part0382Block0030 : CropRoute.batchPackets batchRows_Part0382Block0030 = true := by native_decide
end FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.P382L14794S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0030 0 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0030 0 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L14794S2O0
namespace FifthStrict.CloudRoute.Crop.P382L14804S0O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0030 1 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0030 1 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L14804S0O0
namespace FifthStrict.CloudRoute.Crop.P382L15118S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0030 2 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0030 2 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L15118S1O0
namespace FifthStrict.CloudRoute.Crop.P382L15187S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0030 3 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0030 3 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L15187S1O0
namespace FifthStrict.CloudRoute.Crop.P382L15187S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0030 4 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0030 4 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L15187S2O0
namespace FifthStrict.CloudRoute.Crop.P382L15187S3O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0030 5 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0030 5 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L15187S3O0
namespace FifthStrict.CloudRoute.Crop.P382L15187S4O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0030 6 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0030 6 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L15187S4O0
namespace FifthStrict.CloudRoute.Crop.P382L15187S5O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0030 7 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0030 7 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L15187S5O0
namespace FifthStrict.CloudRoute.Crop.P382L15187S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0030 8 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0030 8 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L15187S6O0
namespace FifthStrict.CloudRoute.Crop.P382L15187S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0030 9 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0030 9 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L15187S7O0
namespace FifthStrict.CloudRoute.Crop.P382L15257S1O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0030 10 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0030 10 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L15257S1O0
namespace FifthStrict.CloudRoute.Crop.P382L15257S2O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0030 11 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0030 11 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L15257S2O0
namespace FifthStrict.CloudRoute.Crop.P382L15257S6O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0030 12 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0030 12 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L15257S6O0
namespace FifthStrict.CloudRoute.Crop.P382L15257S7O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0030 13 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0030 13 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L15257S7O0
namespace FifthStrict.CloudRoute.Crop.P382L15257S8O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0030 14 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0030 14 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L15257S8O0
namespace FifthStrict.CloudRoute.Crop.P382L15257S9O0
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem topology : CropRoute.packetTopology localLedger packet box = true :=
  CropRoute.topology_of_batch batchOK_Part0382Block0030 15 rfl
theorem areaCheck : CropRoute.packetAreaCheck packet box = true :=
  CropRoute.area_of_batch batchOK_Part0382Block0030 15 rfl
theorem area : CropRoute.packetAreaOK packet box := CropRoute.packetAreaCheck_sound _ _ areaCheck
/-- Links must establish exact destination ledger membership and boxes. -/
theorem route (dest : Ledger) (links : ∀ k b, localLedger k = some b → dest k = some b)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p box) :
    U4 < normArea5 p w ∨ member (nativeCoord p) dest := by
  rcases CropRoute.packet_sound localLedger packet box topology area p w inside with yes | ⟨k,b,h,mem⟩
  · exact .inl yes
  · exact .inr ⟨k,b,links k b h,mem⟩
end FifthStrict.CloudRoute.Crop.P382L15257S9O0
